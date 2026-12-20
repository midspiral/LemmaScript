export interface RemoteConfig {
  strict: boolean;
  fsDenyGlob: (path: string) => boolean;
}

export interface RemoteEnv {
  config: RemoteConfig;
}
