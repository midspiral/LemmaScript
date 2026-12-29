export interface RemoteConfig {
  strict: boolean;
  fsDenyGlob: (path: string) => boolean;
}

export interface RemoteEnv {
  config: RemoteConfig;
}

export const remotePath = {
  posix: {
    normalize(p: string): string {
      return p;
    },
  },
};
