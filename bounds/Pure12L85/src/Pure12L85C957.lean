import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211085 : CertTree := (.conflictDup 5 8 8 11)
theorem t211085_ok : checkTreeNode 12 85 18 [1,6,9,11,13,8,4,10,17,3,2] [] [] t211085 = true := by
  decide +kernel
def t211084 : CertTree := (.dual 1 [] [])
theorem t211084_ok : checkTreeNode 12 85 18 [1,6,9,11,13,8,4,10,0,3,2] [17] [] t211084 = true := by
  decide +kernel
def t210784 : CertTree := (.branch false t211084 [(8,t211085)])
theorem t210784_ok : checkTreeNode 12 85 17 [1,6,9,11,13,8,4,10,0,3,2] [] [] t210784 = true := by
  dsimp only [t210784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211084_ok,t211085_ok]
  decide +kernel
def t210783 : CertTree := (.conflictDup 2 5 5 9)
theorem t210783_ok : checkTreeNode 12 85 17 [1,6,16,11,8,10,4,9,12,3,2] [] [] t210783 = true := by
  decide +kernel
def t210782 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210782_ok : checkTreeNode 12 85 17 [1,6,0,11,8,10,4,9,12,3,2] [16] [] t210782 = true := by
  decide +kernel
def t209885 : CertTree := (.conflictDup 2 4 7 9)
theorem t209885_ok : checkTreeNode 12 85 16 [1,6,10,14,11,8,4,9,15,3,2] [] [] t209885 = true := by
  decide +kernel
def t209884 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209884_ok : checkTreeNode 12 85 16 [1,6,10,14,11,8,4,9,0,3,2] [15] [] t209884 = true := by
  decide +kernel
def t209883 : CertTree := (.advance 0 3 t210784)
theorem t209883_ok : checkTreeNode 12 85 16 [1,6,9,11,13,8,4,10,0,3,2] [] [] t209883 = true := by
  dsimp only [t209883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210784_ok]
  decide +kernel
def t209882 : CertTree := (.branch false t210782 [(2,t210783)])
theorem t209882_ok : checkTreeNode 12 85 16 [1,6,0,11,8,10,4,9,12,3,2] [] [] t209882 = true := by
  dsimp only [t209882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210782_ok,t210783_ok]
  decide +kernel
def t206838 : CertTree := (.conflictDup 4 6 8 11)
theorem t206838_ok : checkTreeNode 12 85 15 [1,6,10,0,11,8,4,9,14,3,2] [] [] t206838 = true := by
  decide +kernel
def t206837 : CertTree := (.branch false t209884 [(8,t209885)])
theorem t206837_ok : checkTreeNode 12 85 15 [1,6,10,14,11,8,4,9,0,3,2] [] [] t206837 = true := by
  dsimp only [t206837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209884_ok,t209885_ok]
  decide +kernel
def t206836 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206836_ok : checkTreeNode 12 85 15 [1,6,10,0,11,8,4,9,0,3,2] [14] [] t206836 = true := by
  decide +kernel
def t206835 : CertTree := (.conflictDup 3 6 6 9)
theorem t206835_ok : checkTreeNode 12 85 15 [1,6,0,11,9,8,4,14,10,3,2] [] [] t206835 = true := by
  decide +kernel
def t206834 : CertTree := (.conflictDup 0 3 4 7)
theorem t206834_ok : checkTreeNode 12 85 15 [1,6,14,11,9,8,4,0,10,3,2] [] [] t206834 = true := by
  decide +kernel
def t206833 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206833_ok : checkTreeNode 12 85 15 [1,6,0,11,9,8,4,0,10,3,2] [14] [] t206833 = true := by
  decide +kernel
def t206832 : CertTree := (.conflictDup 3 6 6 9)
theorem t206832_ok : checkTreeNode 12 85 15 [1,6,0,9,11,8,4,14,10,3,2] [] [] t206832 = true := by
  decide +kernel
def t206831 : CertTree := (.conflictDup 2 4 4 7)
theorem t206831_ok : checkTreeNode 12 85 15 [1,6,14,9,11,8,4,0,10,3,2] [] [] t206831 = true := by
  decide +kernel
def t206830 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206830_ok : checkTreeNode 12 85 15 [1,6,0,9,11,8,4,0,10,3,2] [14] [] t206830 = true := by
  decide +kernel
def t206829 : CertTree := (.conflictDup 0 4 7 10)
theorem t206829_ok : checkTreeNode 12 85 15 [1,6,11,9,0,8,4,14,10,3,2] [] [] t206829 = true := by
  decide +kernel
def t206828 : CertTree := (.conflictDup 1 4 4 7)
theorem t206828_ok : checkTreeNode 12 85 15 [1,6,11,9,14,8,4,0,10,3,2] [] [] t206828 = true := by
  decide +kernel
def t206827 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206827_ok : checkTreeNode 12 85 15 [1,6,11,9,0,8,4,0,10,3,2] [14] [] t206827 = true := by
  decide +kernel
def t206826 : CertTree := (.advance 1 3 t209883)
theorem t206826_ok : checkTreeNode 12 85 15 [1,6,9,11,13,8,4,10,0,3,2] [] [] t206826 = true := by
  dsimp only [t206826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209883_ok]
  decide +kernel
def t206825 : CertTree := (.conflictDup 6 8 8 10)
theorem t206825_ok : checkTreeNode 12 85 15 [1,6,9,11,10,8,4,13,14,3,2] [] [] t206825 = true := by
  decide +kernel
def t206824 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206824_ok : checkTreeNode 12 85 15 [1,6,9,11,10,8,4,13,0,3,2] [14] [] t206824 = true := by
  decide +kernel
def t206823 : CertTree := (.advance 8 10 t209882)
theorem t206823_ok : checkTreeNode 12 85 15 [1,6,0,11,8,10,4,9,12,3,2] [] [] t206823 = true := by
  dsimp only [t206823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209882_ok]
  decide +kernel
def t206822 : CertTree := (.conflictDup 4 6 8 11)
theorem t206822_ok : checkTreeNode 12 85 15 [1,6,10,12,8,11,4,9,14,3,2] [] [] t206822 = true := by
  decide +kernel
def t206821 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206821_ok : checkTreeNode 12 85 15 [1,6,10,12,8,11,4,9,0,3,2] [14] [] t206821 = true := by
  decide +kernel
def t197964 : CertTree := (.branch false t206836 [(3,t206837),(8,t206838)])
theorem t197964_ok : checkTreeNode 12 85 14 [1,6,10,0,11,8,4,9,0,3,2] [] [] t197964 = true := by
  dsimp only [t197964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206836_ok,t206837_ok,t206838_ok]
  decide +kernel
def t197963 : CertTree := (.branch false t206833 [(2,t206834),(7,t206835)])
theorem t197963_ok : checkTreeNode 12 85 14 [1,6,0,11,9,8,4,0,10,3,2] [] [] t197963 = true := by
  dsimp only [t197963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206833_ok,t206834_ok,t206835_ok]
  decide +kernel
def t197962 : CertTree := (.conflictDup 3 6 7 11)
theorem t197962_ok : checkTreeNode 12 85 14 [1,6,0,11,9,8,4,10,13,3,2] [] [] t197962 = true := by
  decide +kernel
def t197961 : CertTree := (.conflictDup 0 4 4 8)
theorem t197961_ok : checkTreeNode 12 85 14 [1,6,13,11,9,8,4,10,0,3,2] [] [] t197961 = true := by
  decide +kernel
def t197960 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197960_ok : checkTreeNode 12 85 14 [1,6,0,11,9,8,4,10,0,3,2] [13] [] t197960 = true := by
  decide +kernel
def t197959 : CertTree := (.conflictDup 3 6 7 10)
theorem t197959_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,13,11,3,2] [] [] t197959 = true := by
  decide +kernel
def t197958 : CertTree := (.conflictDup 1 3 3 5)
theorem t197958_ok : checkTreeNode 12 85 14 [1,6,13,10,9,8,4,0,11,3,2] [] [] t197958 = true := by
  decide +kernel
def t197957 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197957_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,0,11,3,2] [13] [] t197957 = true := by
  decide +kernel
def t197956 : CertTree := (.conflictDup 3 6 7 10)
theorem t197956_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,11,13,3,2] [] [] t197956 = true := by
  decide +kernel
def t197955 : CertTree := (.conflictDup 2 4 5 8)
theorem t197955_ok : checkTreeNode 12 85 14 [1,6,13,10,9,8,4,11,0,3,2] [] [] t197955 = true := by
  decide +kernel
def t197954 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197954_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,11,0,3,2] [13] [] t197954 = true := by
  decide +kernel
def t197953 : CertTree := (.branch false t206830 [(2,t206831),(7,t206832)])
theorem t197953_ok : checkTreeNode 12 85 14 [1,6,0,9,11,8,4,0,10,3,2] [] [] t197953 = true := by
  dsimp only [t197953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206830_ok,t206831_ok,t206832_ok]
  decide +kernel
def t197952 : CertTree := (.branch false t206827 [(4,t206828),(7,t206829)])
theorem t197952_ok : checkTreeNode 12 85 14 [1,6,11,9,0,8,4,0,10,3,2] [] [] t197952 = true := by
  dsimp only [t197952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206827_ok,t206828_ok,t206829_ok]
  decide +kernel
def t197951 : CertTree := (.conflictDup 3 6 7 11)
theorem t197951_ok : checkTreeNode 12 85 14 [1,6,0,9,11,8,4,10,13,3,2] [] [] t197951 = true := by
  decide +kernel
def t197950 : CertTree := (.conflictDup 2 4 5 8)
theorem t197950_ok : checkTreeNode 12 85 14 [1,6,13,9,11,8,4,10,0,3,2] [] [] t197950 = true := by
  decide +kernel
def t197949 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197949_ok : checkTreeNode 12 85 14 [1,6,0,9,11,8,4,10,0,3,2] [13] [] t197949 = true := by
  decide +kernel
def t197948 : CertTree := (.conflictDup 0 3 8 11)
theorem t197948_ok : checkTreeNode 12 85 14 [1,6,11,9,0,8,4,10,13,3,2] [] [] t197948 = true := by
  decide +kernel
def t197947 : CertTree := (.conflictDup 3 5 5 8)
theorem t197947_ok : checkTreeNode 12 85 14 [1,6,11,9,13,8,4,10,0,3,2] [] [] t197947 = true := by
  decide +kernel
def t197946 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197946_ok : checkTreeNode 12 85 14 [1,6,11,9,0,8,4,10,0,3,2] [13] [] t197946 = true := by
  decide +kernel
def t197945 : CertTree := (.conflictDup 3 6 7 10)
theorem t197945_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,13,11,3,2] [] [] t197945 = true := by
  decide +kernel
def t197944 : CertTree := (.conflictDup 2 4 4 7)
theorem t197944_ok : checkTreeNode 12 85 14 [1,6,13,9,10,8,4,0,11,3,2] [] [] t197944 = true := by
  decide +kernel
def t197943 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197943_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,0,11,3,2] [13] [] t197943 = true := by
  decide +kernel
def t197942 : CertTree := (.conflictDup 4 6 8 11)
theorem t197942_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,11,13,3,2] [] [] t197942 = true := by
  decide +kernel
def t197941 : CertTree := (.conflictDup 2 4 4 7)
theorem t197941_ok : checkTreeNode 12 85 14 [1,6,13,9,10,8,4,11,0,3,2] [] [] t197941 = true := by
  decide +kernel
def t197940 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197940_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,11,0,3,2] [13] [] t197940 = true := by
  decide +kernel
def t197939 : CertTree := (.conflictDup 1 3 8 10)
theorem t197939_ok : checkTreeNode 12 85 14 [1,6,10,9,0,8,4,11,13,3,2] [] [] t197939 = true := by
  decide +kernel
def t197938 : CertTree := (.conflictDup 1 4 4 7)
theorem t197938_ok : checkTreeNode 12 85 14 [1,6,10,9,13,8,4,11,0,3,2] [] [] t197938 = true := by
  decide +kernel
def t197937 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197937_ok : checkTreeNode 12 85 14 [1,6,10,9,0,8,4,11,0,3,2] [13] [] t197937 = true := by
  decide +kernel
def t197936 : CertTree := (.conflictDup 0 3 8 10)
theorem t197936_ok : checkTreeNode 12 85 14 [1,6,9,0,11,8,4,10,13,3,2] [] [] t197936 = true := by
  decide +kernel
def t197935 : CertTree := (.conflictDup 2 4 5 8)
theorem t197935_ok : checkTreeNode 12 85 14 [1,6,9,13,11,8,4,10,0,3,2] [] [] t197935 = true := by
  decide +kernel
def t197934 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197934_ok : checkTreeNode 12 85 14 [1,6,9,0,11,8,4,10,0,3,2] [13] [] t197934 = true := by
  decide +kernel
def t197933 : CertTree := (.conflictDup 0 3 8 10)
theorem t197933_ok : checkTreeNode 12 85 14 [1,6,9,11,0,8,4,10,13,3,2] [] [] t197933 = true := by
  decide +kernel
def t197932 : CertTree := (.advance 6 8 t206826)
theorem t197932_ok : checkTreeNode 12 85 14 [1,6,9,11,13,8,4,10,0,3,2] [] [] t197932 = true := by
  dsimp only [t197932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206826_ok]
  decide +kernel
def t197931 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197931_ok : checkTreeNode 12 85 14 [1,6,9,11,0,8,4,10,0,3,2] [13] [] t197931 = true := by
  decide +kernel
def t197930 : CertTree := (.conflictDup 4 6 8 11)
theorem t197930_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,0,13,3,2] [] [] t197930 = true := by
  decide +kernel
def t197929 : CertTree := (.branch false t206824 [(8,t206825)])
theorem t197929_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,13,0,3,2] [] [] t197929 = true := by
  dsimp only [t197929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206824_ok,t206825_ok]
  decide +kernel
def t197928 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197928_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,0,0,3,2] [13] [] t197928 = true := by
  decide +kernel
def t197927 : CertTree := (.conflictDup 4 7 7 11)
theorem t197927_ok : checkTreeNode 12 85 14 [1,6,0,10,8,13,4,11,9,3,2] [] [] t197927 = true := by
  decide +kernel
def t197926 : CertTree := (.conflictDup 2 4 7 10)
theorem t197926_ok : checkTreeNode 12 85 14 [1,6,13,10,8,0,4,11,9,3,2] [] [] t197926 = true := by
  decide +kernel
def t197925 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197925_ok : checkTreeNode 12 85 14 [1,6,0,10,8,0,4,11,9,3,2] [13] [] t197925 = true := by
  decide +kernel
def t197924 : CertTree := (.conflictDup 3 6 6 10)
theorem t197924_ok : checkTreeNode 12 85 14 [1,6,0,10,8,11,4,13,9,3,2] [] [] t197924 = true := by
  decide +kernel
def t197923 : CertTree := (.conflictDup 2 4 4 7)
theorem t197923_ok : checkTreeNode 12 85 14 [1,6,13,10,8,11,4,0,9,3,2] [] [] t197923 = true := by
  decide +kernel
def t197922 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197922_ok : checkTreeNode 12 85 14 [1,6,0,10,8,11,4,0,9,3,2] [13] [] t197922 = true := by
  decide +kernel
def t197921 : CertTree := (.conflictDup 1 4 7 11)
theorem t197921_ok : checkTreeNode 12 85 14 [1,6,10,11,8,0,4,13,9,3,2] [] [] t197921 = true := by
  decide +kernel
def t197920 : CertTree := (.conflictDup 0 3 5 7)
theorem t197920_ok : checkTreeNode 12 85 14 [1,6,10,11,8,13,4,0,9,3,2] [] [] t197920 = true := by
  decide +kernel
def t197919 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t197919_ok : checkTreeNode 12 85 14 [1,6,10,11,8,0,4,0,9,3,2] [13] [] t197919 = true := by
  decide +kernel
def t197918 : CertTree := (.advance 5 7 t206823)
theorem t197918_ok : checkTreeNode 12 85 14 [1,6,0,11,8,10,4,9,12,3,2] [] [] t197918 = true := by
  dsimp only [t197918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206823_ok]
  decide +kernel
def t197917 : CertTree := (.branch false t206821 [(8,t206822)])
theorem t197917_ok : checkTreeNode 12 85 14 [1,6,10,12,8,11,4,9,0,3,2] [] [] t197917 = true := by
  dsimp only [t197917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206821_ok,t206822_ok]
  decide +kernel
def t178580 : CertTree := (.advance 6 8 t197964)
theorem t178580_ok : checkTreeNode 12 85 13 [1,6,10,0,11,8,4,9,0,3,2] [] [] t178580 = true := by
  dsimp only [t178580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197964_ok]
  decide +kernel
def t178579 : CertTree := (.advance 8 10 t197963)
theorem t178579_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,4,0,10,3,2] [] [] t178579 = true := by
  dsimp only [t178579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197963_ok]
  decide +kernel
def t178578 : CertTree := (.branch false t197960 [(2,t197961),(8,t197962)])
theorem t178578_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,4,10,0,3,2] [] [] t178578 = true := by
  dsimp only [t178578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197960_ok,t197961_ok,t197962_ok]
  decide +kernel
def t178577 : CertTree := (.branch false t197957 [(2,t197958),(7,t197959)])
theorem t178577_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,4,0,11,3,2] [] [] t178577 = true := by
  dsimp only [t178577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197957_ok,t197958_ok,t197959_ok]
  decide +kernel
def t178576 : CertTree := (.branch false t197954 [(2,t197955),(8,t197956)])
theorem t178576_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,4,11,0,3,2] [] [] t178576 = true := by
  dsimp only [t178576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197954_ok,t197955_ok,t197956_ok]
  decide +kernel
def t178575 : CertTree := (.advance 8 10 t197953)
theorem t178575_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,4,0,10,3,2] [] [] t178575 = true := by
  dsimp only [t178575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197953_ok]
  decide +kernel
def t178574 : CertTree := (.advance 8 10 t197952)
theorem t178574_ok : checkTreeNode 12 85 13 [1,6,11,9,0,8,4,0,10,3,2] [] [] t178574 = true := by
  dsimp only [t178574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197952_ok]
  decide +kernel
def t178573 : CertTree := (.branch false t197949 [(2,t197950),(8,t197951)])
theorem t178573_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,4,10,0,3,2] [] [] t178573 = true := by
  dsimp only [t178573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197949_ok,t197950_ok,t197951_ok]
  decide +kernel
def t178572 : CertTree := (.branch false t197946 [(4,t197947),(8,t197948)])
theorem t178572_ok : checkTreeNode 12 85 13 [1,6,11,9,0,8,4,10,0,3,2] [] [] t178572 = true := by
  dsimp only [t178572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197946_ok,t197947_ok,t197948_ok]
  decide +kernel
def t178571 : CertTree := (.branch false t197943 [(2,t197944),(7,t197945)])
theorem t178571_ok : checkTreeNode 12 85 13 [1,6,0,9,10,8,4,0,11,3,2] [] [] t178571 = true := by
  dsimp only [t178571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197943_ok,t197944_ok,t197945_ok]
  decide +kernel
def t178570 : CertTree := (.branch false t197940 [(2,t197941),(8,t197942)])
theorem t178570_ok : checkTreeNode 12 85 13 [1,6,0,9,10,8,4,11,0,3,2] [] [] t178570 = true := by
  dsimp only [t178570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197940_ok,t197941_ok,t197942_ok]
  decide +kernel
def t178569 : CertTree := (.branch false t197937 [(4,t197938),(8,t197939)])
theorem t178569_ok : checkTreeNode 12 85 13 [1,6,10,9,0,8,4,11,0,3,2] [] [] t178569 = true := by
  dsimp only [t178569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197937_ok,t197938_ok,t197939_ok]
  decide +kernel
def t178568 : CertTree := (.branch false t197934 [(3,t197935),(8,t197936)])
theorem t178568_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,4,10,0,3,2] [] [] t178568 = true := by
  dsimp only [t178568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197934_ok,t197935_ok,t197936_ok]
  decide +kernel
def t178567 : CertTree := (.branch false t197931 [(4,t197932),(8,t197933)])
theorem t178567_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,4,10,0,3,2] [] [] t178567 = true := by
  dsimp only [t178567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197931_ok,t197932_ok,t197933_ok]
  decide +kernel
def t178566 : CertTree := (.branch false t197928 [(7,t197929),(8,t197930)])
theorem t178566_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,4,0,0,3,2] [] [] t178566 = true := by
  dsimp only [t178566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197928_ok,t197929_ok,t197930_ok]
  decide +kernel
def t178565 : CertTree := (.branch false t197925 [(2,t197926),(5,t197927)])
theorem t178565_ok : checkTreeNode 12 85 13 [1,6,0,10,8,0,4,11,9,3,2] [] [] t178565 = true := by
  dsimp only [t178565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197925_ok,t197926_ok,t197927_ok]
  decide +kernel
def t178564 : CertTree := (.branch false t197922 [(2,t197923),(7,t197924)])
theorem t178564_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,4,0,9,3,2] [] [] t178564 = true := by
  dsimp only [t178564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197922_ok,t197923_ok,t197924_ok]
  decide +kernel
def t178563 : CertTree := (.branch false t197919 [(5,t197920),(7,t197921)])
theorem t178563_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,4,0,9,3,2] [] [] t178563 = true := by
  dsimp only [t178563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197919_ok,t197920_ok,t197921_ok]
  decide +kernel
def t178562 : CertTree := (.advance 6 8 t197918)
theorem t178562_ok : checkTreeNode 12 85 13 [1,6,0,11,8,10,4,9,12,3,2] [] [] t178562 = true := by
  dsimp only [t178562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197918_ok]
  decide +kernel
def t178561 : CertTree := (.conflictDup 2 4 5 8)
theorem t178561_ok : checkTreeNode 12 85 13 [1,6,12,11,8,10,4,9,0,3,2] [] [] t178561 = true := by
  decide +kernel
def t178560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178560_ok : checkTreeNode 12 85 13 [1,6,0,11,8,10,4,9,0,3,2] [12] [] t178560 = true := by
  decide +kernel
def t178559 : CertTree := (.conflictDup 5 7 8 11)
theorem t178559_ok : checkTreeNode 12 85 13 [1,6,0,10,8,12,4,9,11,3,2] [] [] t178559 = true := by
  decide +kernel
def t178558 : CertTree := (.conflictDup 0 4 6 11)
theorem t178558_ok : checkTreeNode 12 85 13 [1,6,12,10,8,0,4,9,11,3,2] [] [] t178558 = true := by
  decide +kernel
def t178557 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178557_ok : checkTreeNode 12 85 13 [1,6,0,10,8,0,4,9,11,3,2] [12] [] t178557 = true := by
  decide +kernel
def t178556 : CertTree := (.conflictDup 5 7 8 10)
theorem t178556_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,4,9,12,3,2] [] [] t178556 = true := by
  decide +kernel
def t178555 : CertTree := (.conflictDup 0 3 4 6)
theorem t178555_ok : checkTreeNode 12 85 13 [1,6,12,10,8,11,4,9,0,3,2] [] [] t178555 = true := by
  decide +kernel
def t178554 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178554_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,4,9,0,3,2] [12] [] t178554 = true := by
  decide +kernel
def t178553 : CertTree := (.conflictDup 0 3 8 11)
theorem t178553_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,4,9,12,3,2] [] [] t178553 = true := by
  decide +kernel
def t178552 : CertTree := (.advance 6 8 t197917)
theorem t178552_ok : checkTreeNode 12 85 13 [1,6,10,12,8,11,4,9,0,3,2] [] [] t178552 = true := by
  dsimp only [t178552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197917_ok]
  decide +kernel
def t178551 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t178551_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,4,9,0,3,2] [12] [] t178551 = true := by
  decide +kernel
def t178550 : CertTree := (.conflictDup 0 3 8 11)
theorem t178550_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,4,9,12,3,2] [] [] t178550 = true := by
  decide +kernel
def t178549 : CertTree := (.conflictDup 1 3 5 7)
theorem t178549_ok : checkTreeNode 12 85 13 [1,6,10,11,8,12,4,9,0,3,2] [] [] t178549 = true := by
  decide +kernel
def t178548 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178548_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,4,9,0,3,2] [12] [] t178548 = true := by
  decide +kernel
def t178547 : CertTree := (.conflictDup 4 6 8 11)
theorem t178547_ok : checkTreeNode 12 85 13 [1,6,0,11,8,9,4,10,12,3,2] [] [] t178547 = true := by
  decide +kernel
def t178546 : CertTree := (.conflictDup 2 4 5 8)
theorem t178546_ok : checkTreeNode 12 85 13 [1,6,12,11,8,9,4,10,0,3,2] [] [] t178546 = true := by
  decide +kernel
def t178545 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178545_ok : checkTreeNode 12 85 13 [1,6,0,11,8,9,4,10,0,3,2] [12] [] t178545 = true := by
  decide +kernel
def t178544 : CertTree := (.conflictDup 6 8 8 11)
theorem t178544_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,12,11,3,2] [] [] t178544 = true := by
  decide +kernel
def t178543 : CertTree := (.conflictDup 1 3 3 5)
theorem t178543_ok : checkTreeNode 12 85 13 [1,6,12,10,8,9,4,0,11,3,2] [] [] t178543 = true := by
  decide +kernel
def t178542 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t178542_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,0,11,3,2] [12] [] t178542 = true := by
  decide +kernel
def t178541 : CertTree := (.conflictDup 4 6 8 11)
theorem t178541_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,11,12,3,2] [] [] t178541 = true := by
  decide +kernel
def t178540 : CertTree := (.conflictDup 1 3 3 5)
theorem t178540_ok : checkTreeNode 12 85 13 [1,6,12,10,8,9,4,11,0,3,2] [] [] t178540 = true := by
  decide +kernel
def t178539 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178539_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,11,0,3,2] [12] [] t178539 = true := by
  decide +kernel
def t178538 : CertTree := (.conflictDup 3 5 8 11)
theorem t178538_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,4,10,12,3,2] [] [] t178538 = true := by
  decide +kernel
def t178537 : CertTree := (.conflictDup 0 3 4 6)
theorem t178537_ok : checkTreeNode 12 85 13 [1,6,12,9,8,11,4,10,0,3,2] [] [] t178537 = true := by
  decide +kernel
def t178536 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178536_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,4,10,0,3,2] [12] [] t178536 = true := by
  decide +kernel
def t178535 : CertTree := (.conflictDup 3 5 8 11)
theorem t178535_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,11,12,3,2] [] [] t178535 = true := by
  decide +kernel
def t178534 : CertTree := (.conflictDup 1 3 4 6)
theorem t178534_ok : checkTreeNode 12 85 13 [1,6,12,9,8,10,4,11,0,3,2] [] [] t178534 = true := by
  decide +kernel
def t178533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178533_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,11,0,3,2] [12] [] t178533 = true := by
  decide +kernel
def t178532 : CertTree := (.conflictDup 1 3 8 10)
theorem t178532_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,4,10,12,3,2] [] [] t178532 = true := by
  decide +kernel
def t178531 : CertTree := (.conflictDup 1 4 5 8)
theorem t178531_ok : checkTreeNode 12 85 13 [1,6,9,11,8,12,4,10,0,3,2] [] [] t178531 = true := by
  decide +kernel
def t178530 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178530_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,4,10,0,3,2] [12] [] t178530 = true := by
  decide +kernel
def t178529 : CertTree := (.conflictDup 1 3 8 10)
theorem t178529_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,0,12,3,2] [] [] t178529 = true := by
  decide +kernel
def t178528 : CertTree := (.conflictDup 0 3 6 8)
theorem t178528_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,12,0,3,2] [] [] t178528 = true := by
  decide +kernel
def t178527 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t178527_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,0,0,3,2] [12] [] t178527 = true := by
  decide +kernel
def t145948 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t145948_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,4,9,11,3,2] [] [] t145948 = true := by
  decide +kernel
def t145947 : CertTree := (.conflictDup 3 5 5 8)
theorem t145947_ok : checkTreeNode 12 85 12 [1,6,0,11,10,8,4,9,0,3,2] [] [] t145947 = true := by
  decide +kernel
def t145946 : CertTree := (.conflictDup 0 3 4 6)
theorem t145946_ok : checkTreeNode 12 85 12 [1,6,11,0,10,8,4,9,0,3,2] [] [] t145946 = true := by
  decide +kernel
def t145945 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145945_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,4,9,0,3,2] [11] [] t145945 = true := by
  decide +kernel
def t145944 : CertTree := (.dual 10 [(1,p 0x2239482c418820c2),(2,p 0x529418c6)] [])
theorem t145944_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,4,9,11,3,2] [] [] t145944 = true := by
  decide +kernel
def t145943 : CertTree := (.conflictDup 3 5 5 8)
theorem t145943_ok : checkTreeNode 12 85 12 [1,6,0,10,11,8,4,9,0,3,2] [] [] t145943 = true := by
  decide +kernel
def t145942 : CertTree := (.conflictDup 2 4 5 8)
theorem t145942_ok : checkTreeNode 12 85 12 [1,6,11,10,0,8,4,9,0,3,2] [] [] t145942 = true := by
  decide +kernel
def t145941 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145941_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,4,9,0,3,2] [11] [] t145941 = true := by
  decide +kernel
def t145940 : CertTree := (.conflictDup 1 3 8 11)
theorem t145940_ok : checkTreeNode 12 85 12 [1,6,10,0,0,8,4,9,11,3,2] [] [] t145940 = true := by
  decide +kernel
def t145939 : CertTree := (.advance 5 7 t178580)
theorem t145939_ok : checkTreeNode 12 85 12 [1,6,10,0,11,8,4,9,0,3,2] [] [] t145939 = true := by
  dsimp only [t145939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178580_ok]
  decide +kernel
def t145938 : CertTree := (.conflictDup 2 4 5 8)
theorem t145938_ok : checkTreeNode 12 85 12 [1,6,10,11,0,8,4,9,0,3,2] [] [] t145938 = true := by
  decide +kernel
def t145937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145937_ok : checkTreeNode 12 85 12 [1,6,10,0,0,8,4,9,0,3,2] [11] [] t145937 = true := by
  decide +kernel
def t145936 : CertTree := (.conflictDup 6 8 8 11)
theorem t145936_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,11,10,3,2] [] [] t145936 = true := by
  decide +kernel
def t145935 : CertTree := (.advance 5 7 t178579)
theorem t145935_ok : checkTreeNode 12 85 12 [1,6,0,11,9,8,4,0,10,3,2] [] [] t145935 = true := by
  dsimp only [t145935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178579_ok]
  decide +kernel
def t145934 : CertTree := (.conflictDup 1 3 4 6)
theorem t145934_ok : checkTreeNode 12 85 12 [1,6,11,0,9,8,4,0,10,3,2] [] [] t145934 = true := by
  decide +kernel
def t145933 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t145933_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,0,10,3,2] [11] [] t145933 = true := by
  decide +kernel
def t145932 : CertTree := (.conflictDup 6 8 8 10)
theorem t145932_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,10,11,3,2] [] [] t145932 = true := by
  decide +kernel
def t145931 : CertTree := (.advance 5 7 t178578)
theorem t145931_ok : checkTreeNode 12 85 12 [1,6,0,11,9,8,4,10,0,3,2] [] [] t145931 = true := by
  dsimp only [t145931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178578_ok]
  decide +kernel
def t145930 : CertTree := (.conflictDup 1 3 4 6)
theorem t145930_ok : checkTreeNode 12 85 12 [1,6,11,0,9,8,4,10,0,3,2] [] [] t145930 = true := by
  decide +kernel
def t145929 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145929_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,10,0,3,2] [11] [] t145929 = true := by
  decide +kernel
def t145928 : CertTree := (.advance 5 7 t178577)
theorem t145928_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,0,11,3,2] [] [] t145928 = true := by
  dsimp only [t145928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178577_ok]
  decide +kernel
def t145927 : CertTree := (.advance 5 7 t178576)
theorem t145927_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,11,0,3,2] [] [] t145927 = true := by
  dsimp only [t145927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178576_ok]
  decide +kernel
def t145926 : CertTree := (.conflictDup 2 4 4 7)
theorem t145926_ok : checkTreeNode 12 85 12 [1,6,11,10,9,8,4,0,0,3,2] [] [] t145926 = true := by
  decide +kernel
def t145925 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145925_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,0,0,3,2] [11] [] t145925 = true := by
  decide +kernel
def t145924 : CertTree := (.conflictDup 6 8 8 11)
theorem t145924_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,11,10,3,2] [] [] t145924 = true := by
  decide +kernel
def t145923 : CertTree := (.advance 5 7 t178575)
theorem t145923_ok : checkTreeNode 12 85 12 [1,6,0,9,11,8,4,0,10,3,2] [] [] t145923 = true := by
  dsimp only [t145923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178575_ok]
  decide +kernel
def t145922 : CertTree := (.advance 5 7 t178574)
theorem t145922_ok : checkTreeNode 12 85 12 [1,6,11,9,0,8,4,0,10,3,2] [] [] t145922 = true := by
  dsimp only [t145922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178574_ok]
  decide +kernel
def t145921 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t145921_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,0,10,3,2] [11] [] t145921 = true := by
  decide +kernel
def t145920 : CertTree := (.conflictDup 6 8 8 10)
theorem t145920_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,10,11,3,2] [] [] t145920 = true := by
  decide +kernel
def t145919 : CertTree := (.advance 5 7 t178573)
theorem t145919_ok : checkTreeNode 12 85 12 [1,6,0,9,11,8,4,10,0,3,2] [] [] t145919 = true := by
  dsimp only [t145919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178573_ok]
  decide +kernel
def t145918 : CertTree := (.advance 5 7 t178572)
theorem t145918_ok : checkTreeNode 12 85 12 [1,6,11,9,0,8,4,10,0,3,2] [] [] t145918 = true := by
  dsimp only [t145918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178572_ok]
  decide +kernel
def t145917 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145917_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,10,0,3,2] [11] [] t145917 = true := by
  decide +kernel
def t145916 : CertTree := (.advance 5 7 t178571)
theorem t145916_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,0,11,3,2] [] [] t145916 = true := by
  dsimp only [t145916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178571_ok]
  decide +kernel
def t145915 : CertTree := (.advance 5 7 t178570)
theorem t145915_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,11,0,3,2] [] [] t145915 = true := by
  dsimp only [t145915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178570_ok]
  decide +kernel
def t145914 : CertTree := (.conflictDup 0 3 4 6)
theorem t145914_ok : checkTreeNode 12 85 12 [1,6,11,9,10,8,4,0,0,3,2] [] [] t145914 = true := by
  decide +kernel
def t145913 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145913_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,0,0,3,2] [11] [] t145913 = true := by
  decide +kernel
def t145912 : CertTree := (.conflictDup 1 3 8 11)
theorem t145912_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,0,11,3,2] [] [] t145912 = true := by
  decide +kernel
def t145911 : CertTree := (.advance 5 7 t178569)
theorem t145911_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,11,0,3,2] [] [] t145911 = true := by
  dsimp only [t145911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178569_ok]
  decide +kernel
def t145910 : CertTree := (.conflictDup 2 4 4 6)
theorem t145910_ok : checkTreeNode 12 85 12 [1,6,10,9,11,8,4,0,0,3,2] [] [] t145910 = true := by
  decide +kernel
def t145909 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145909_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,0,0,3,2] [11] [] t145909 = true := by
  decide +kernel
def t145908 : CertTree := (.conflictDup 0 3 8 11)
theorem t145908_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,4,10,11,3,2] [] [] t145908 = true := by
  decide +kernel
def t145907 : CertTree := (.advance 5 7 t178568)
theorem t145907_ok : checkTreeNode 12 85 12 [1,6,9,0,11,8,4,10,0,3,2] [] [] t145907 = true := by
  dsimp only [t145907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178568_ok]
  decide +kernel
def t145906 : CertTree := (.advance 5 7 t178567)
theorem t145906_ok : checkTreeNode 12 85 12 [1,6,9,11,0,8,4,10,0,3,2] [] [] t145906 = true := by
  dsimp only [t145906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178567_ok]
  decide +kernel
def t145905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145905_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,4,10,0,3,2] [11] [] t145905 = true := by
  decide +kernel
def t145904 : CertTree := (.conflictDup 0 3 8 11)
theorem t145904_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,0,11,3,2] [] [] t145904 = true := by
  decide +kernel
def t145903 : CertTree := (.conflictDup 1 3 6 8)
theorem t145903_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,11,0,3,2] [] [] t145903 = true := by
  decide +kernel
def t145902 : CertTree := (.advance 5 7 t178566)
theorem t145902_ok : checkTreeNode 12 85 12 [1,6,9,11,10,8,4,0,0,3,2] [] [] t145902 = true := by
  dsimp only [t145902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178566_ok]
  decide +kernel
def t145901 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145901_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,0,0,3,2] [11] [] t145901 = true := by
  decide +kernel
def t145900 : CertTree := (.conflictDup 0 3 8 11)
theorem t145900_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,0,11,3,2] [] [] t145900 = true := by
  decide +kernel
def t145899 : CertTree := (.conflictDup 1 3 6 8)
theorem t145899_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,11,0,3,2] [] [] t145899 = true := by
  decide +kernel
def t145898 : CertTree := (.conflictDup 2 4 4 6)
theorem t145898_ok : checkTreeNode 12 85 12 [1,6,9,10,11,8,4,0,0,3,2] [] [] t145898 = true := by
  decide +kernel
def t145897 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145897_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,0,0,3,2] [11] [] t145897 = true := by
  decide +kernel
def t145896 : CertTree := (.advance 8 10 t178565)
theorem t145896_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,11,9,3,2] [] [] t145896 = true := by
  dsimp only [t145896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178565_ok]
  decide +kernel
def t145895 : CertTree := (.advance 8 10 t178564)
theorem t145895_ok : checkTreeNode 12 85 12 [1,6,0,10,8,11,4,0,9,3,2] [] [] t145895 = true := by
  dsimp only [t145895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178564_ok]
  decide +kernel
def t145894 : CertTree := (.conflictDup 0 3 3 5)
theorem t145894_ok : checkTreeNode 12 85 12 [1,6,11,10,8,0,4,0,9,3,2] [] [] t145894 = true := by
  decide +kernel
def t145893 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t145893_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,0,9,3,2] [11] [] t145893 = true := by
  decide +kernel
def t145892 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t145892_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,11,9,3,2] [] [] t145892 = true := by
  decide +kernel
def t145891 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t145891_ok : checkTreeNode 12 85 12 [1,6,10,0,8,11,4,0,9,3,2] [] [] t145891 = true := by
  decide +kernel
def t145890 : CertTree := (.advance 8 10 t178563)
theorem t145890_ok : checkTreeNode 12 85 12 [1,6,10,11,8,0,4,0,9,3,2] [] [] t145890 = true := by
  dsimp only [t145890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178563_ok]
  decide +kernel
def t145889 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t145889_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,0,9,3,2] [11] [] t145889 = true := by
  decide +kernel
def t145888 : CertTree := (.conflictDup 5 7 8 10)
theorem t145888_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,4,9,11,3,2] [] [] t145888 = true := by
  decide +kernel
def t145887 : CertTree := (.branch false t178560 [(2,t178561),(8,t178562)])
theorem t145887_ok : checkTreeNode 12 85 12 [1,6,0,11,8,10,4,9,0,3,2] [] [] t145887 = true := by
  dsimp only [t145887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178560_ok,t178561_ok,t178562_ok]
  decide +kernel
def t145886 : CertTree := (.conflictDup 0 3 4 6)
theorem t145886_ok : checkTreeNode 12 85 12 [1,6,11,0,8,10,4,9,0,3,2] [] [] t145886 = true := by
  decide +kernel
def t145885 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145885_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,4,9,0,3,2] [11] [] t145885 = true := by
  decide +kernel
def t145884 : CertTree := (.branch false t178557 [(2,t178558),(5,t178559)])
theorem t145884_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,9,11,3,2] [] [] t145884 = true := by
  dsimp only [t145884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178557_ok,t178558_ok,t178559_ok]
  decide +kernel
def t145883 : CertTree := (.branch false t178554 [(2,t178555),(8,t178556)])
theorem t145883_ok : checkTreeNode 12 85 12 [1,6,0,10,8,11,4,9,0,3,2] [] [] t145883 = true := by
  dsimp only [t145883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178554_ok,t178555_ok,t178556_ok]
  decide +kernel
def t145882 : CertTree := (.conflictDup 0 3 3 5)
theorem t145882_ok : checkTreeNode 12 85 12 [1,6,11,10,8,0,4,9,0,3,2] [] [] t145882 = true := by
  decide +kernel
def t145881 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145881_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,9,0,3,2] [11] [] t145881 = true := by
  decide +kernel
def t145880 : CertTree := (.conflictDup 1 3 8 11)
theorem t145880_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,9,11,3,2] [] [] t145880 = true := by
  decide +kernel
def t145879 : CertTree := (.branch false t178551 [(3,t178552),(8,t178553)])
theorem t145879_ok : checkTreeNode 12 85 12 [1,6,10,0,8,11,4,9,0,3,2] [] [] t145879 = true := by
  dsimp only [t145879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178551_ok,t178552_ok,t178553_ok]
  decide +kernel
def t145878 : CertTree := (.branch false t178548 [(5,t178549),(8,t178550)])
theorem t145878_ok : checkTreeNode 12 85 12 [1,6,10,11,8,0,4,9,0,3,2] [] [] t145878 = true := by
  dsimp only [t145878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178548_ok,t178549_ok,t178550_ok]
  decide +kernel
def t145877 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145877_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,9,0,3,2] [11] [] t145877 = true := by
  decide +kernel
def t145876 : CertTree := (.conflictDup 6 8 8 10)
theorem t145876_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,10,11,3,2] [] [] t145876 = true := by
  decide +kernel
def t145875 : CertTree := (.branch false t178545 [(2,t178546),(8,t178547)])
theorem t145875_ok : checkTreeNode 12 85 12 [1,6,0,11,8,9,4,10,0,3,2] [] [] t145875 = true := by
  dsimp only [t145875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178545_ok,t178546_ok,t178547_ok]
  decide +kernel
def t145874 : CertTree := (.conflictDup 1 3 4 6)
theorem t145874_ok : checkTreeNode 12 85 12 [1,6,11,0,8,9,4,10,0,3,2] [] [] t145874 = true := by
  decide +kernel
def t145873 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145873_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,10,0,3,2] [11] [] t145873 = true := by
  decide +kernel
def t145872 : CertTree := (.branch false t178542 [(2,t178543),(7,t178544)])
theorem t145872_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,0,11,3,2] [] [] t145872 = true := by
  dsimp only [t145872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178542_ok,t178543_ok,t178544_ok]
  decide +kernel
def t145871 : CertTree := (.branch false t178539 [(2,t178540),(8,t178541)])
theorem t145871_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,11,0,3,2] [] [] t145871 = true := by
  dsimp only [t145871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178539_ok,t178540_ok,t178541_ok]
  decide +kernel
def t145870 : CertTree := (.conflictDup 2 4 4 7)
theorem t145870_ok : checkTreeNode 12 85 12 [1,6,11,10,8,9,4,0,0,3,2] [] [] t145870 = true := by
  decide +kernel
def t145869 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145869_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,0,0,3,2] [11] [] t145869 = true := by
  decide +kernel
def t145868 : CertTree := (.conflictDup 6 8 8 11)
theorem t145868_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,11,10,3,2] [] [] t145868 = true := by
  decide +kernel
def t145867 : CertTree := (.conflictDup 5 7 8 11)
theorem t145867_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,4,0,10,3,2] [] [] t145867 = true := by
  decide +kernel
def t145866 : CertTree := (.conflictDup 1 3 3 5)
theorem t145866_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,4,0,10,3,2] [] [] t145866 = true := by
  decide +kernel
def t145865 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t145865_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,0,10,3,2] [11] [] t145865 = true := by
  decide +kernel
def t145864 : CertTree := (.conflictDup 6 8 8 10)
theorem t145864_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,10,11,3,2] [] [] t145864 = true := by
  decide +kernel
def t145863 : CertTree := (.branch false t178536 [(2,t178537),(8,t178538)])
theorem t145863_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,4,10,0,3,2] [] [] t145863 = true := by
  dsimp only [t145863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178536_ok,t178537_ok,t178538_ok]
  decide +kernel
def t145862 : CertTree := (.conflictDup 1 3 3 5)
theorem t145862_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,4,10,0,3,2] [] [] t145862 = true := by
  decide +kernel
def t145861 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145861_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,10,0,3,2] [11] [] t145861 = true := by
  decide +kernel
def t145860 : CertTree := (.conflictDup 5 7 8 10)
theorem t145860_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,0,11,3,2] [] [] t145860 = true := by
  decide +kernel
def t145859 : CertTree := (.branch false t178533 [(2,t178534),(8,t178535)])
theorem t145859_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,11,0,3,2] [] [] t145859 = true := by
  dsimp only [t145859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178533_ok,t178534_ok,t178535_ok]
  decide +kernel
def t145858 : CertTree := (.conflictDup 0 3 4 6)
theorem t145858_ok : checkTreeNode 12 85 12 [1,6,11,9,8,10,4,0,0,3,2] [] [] t145858 = true := by
  decide +kernel
def t145857 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145857_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,0,0,3,2] [11] [] t145857 = true := by
  decide +kernel
def t145856 : CertTree := (.conflictDup 0 3 8 11)
theorem t145856_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,4,10,11,3,2] [] [] t145856 = true := by
  decide +kernel
def t145855 : CertTree := (.conflictDup 1 3 5 7)
theorem t145855_ok : checkTreeNode 12 85 12 [1,6,9,0,8,11,4,10,0,3,2] [] [] t145855 = true := by
  decide +kernel
def t145854 : CertTree := (.branch false t178530 [(5,t178531),(8,t178532)])
theorem t145854_ok : checkTreeNode 12 85 12 [1,6,9,11,8,0,4,10,0,3,2] [] [] t145854 = true := by
  dsimp only [t145854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178530_ok,t178531_ok,t178532_ok]
  decide +kernel
def t145853 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145853_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,4,10,0,3,2] [11] [] t145853 = true := by
  decide +kernel
def t145852 : CertTree := (.conflictDup 0 3 8 11)
theorem t145852_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,0,11,3,2] [] [] t145852 = true := by
  decide +kernel
def t145851 : CertTree := (.conflictDup 1 3 6 8)
theorem t145851_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,11,0,3,2] [] [] t145851 = true := by
  decide +kernel
def t145850 : CertTree := (.branch false t178527 [(7,t178528),(8,t178529)])
theorem t145850_ok : checkTreeNode 12 85 12 [1,6,9,11,8,10,4,0,0,3,2] [] [] t145850 = true := by
  dsimp only [t145850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178527_ok,t178528_ok,t178529_ok]
  decide +kernel
def t145849 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145849_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,0,0,3,2] [11] [] t145849 = true := by
  decide +kernel
def t145848 : CertTree := (.conflictDup 0 3 8 11)
theorem t145848_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,0,11,3,2] [] [] t145848 = true := by
  decide +kernel
def t145847 : CertTree := (.conflictDup 1 3 6 8)
theorem t145847_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,11,0,3,2] [] [] t145847 = true := by
  decide +kernel
def t145846 : CertTree := (.conflictDup 1 3 5 7)
theorem t145846_ok : checkTreeNode 12 85 12 [1,6,9,10,8,11,4,0,0,3,2] [] [] t145846 = true := by
  decide +kernel
def t145845 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t145845_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,0,0,3,2] [11] [] t145845 = true := by
  decide +kernel
def t106307 : CertTree := (.conflictDup 6 8 8 10)
theorem t106307_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,4,9,10,3,2] [] [] t106307 = true := by
  decide +kernel
def t106306 : CertTree := (.branch false t145945 [(2,t145946),(3,t145947),(8,t145948)])
theorem t106306_ok : checkTreeNode 12 85 11 [1,6,0,0,10,8,4,9,0,3,2] [] [] t106306 = true := by
  dsimp only [t106306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145945_ok,t145946_ok,t145947_ok,t145948_ok]
  decide +kernel
def t106305 : CertTree := (.branch false t145941 [(2,t145942),(4,t145943),(8,t145944)])
theorem t106305_ok : checkTreeNode 12 85 11 [1,6,0,10,0,8,4,9,0,3,2] [] [] t106305 = true := by
  dsimp only [t106305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145941_ok,t145942_ok,t145943_ok,t145944_ok]
  decide +kernel
def t106304 : CertTree := (.branch false t145937 [(3,t145938),(4,t145939),(8,t145940)])
theorem t106304_ok : checkTreeNode 12 85 11 [1,6,10,0,0,8,4,9,0,3,2] [] [] t106304 = true := by
  dsimp only [t106304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145937_ok,t145938_ok,t145939_ok,t145940_ok]
  decide +kernel
def t106303 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106303_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,4,9,0,3,2] [10] [] t106303 = true := by
  decide +kernel
def t106302 : CertTree := (.branch false t145933 [(2,t145934),(3,t145935),(7,t145936)])
theorem t106302_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,0,10,3,2] [] [] t106302 = true := by
  dsimp only [t106302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145933_ok,t145934_ok,t145935_ok,t145936_ok]
  decide +kernel
def t106301 : CertTree := (.branch false t145929 [(2,t145930),(3,t145931),(8,t145932)])
theorem t106301_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,10,0,3,2] [] [] t106301 = true := by
  dsimp only [t106301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145929_ok,t145930_ok,t145931_ok,t145932_ok]
  decide +kernel
def t106300 : CertTree := (.branch false t145925 [(2,t145926),(7,t145927),(8,t145928)])
theorem t106300_ok : checkTreeNode 12 85 11 [1,6,0,10,9,8,4,0,0,3,2] [] [] t106300 = true := by
  dsimp only [t106300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145925_ok,t145926_ok,t145927_ok,t145928_ok]
  decide +kernel
def t106299 : CertTree := (.conflictDup 0 3 4 6)
theorem t106299_ok : checkTreeNode 12 85 11 [1,6,10,0,9,8,4,0,0,3,2] [] [] t106299 = true := by
  decide +kernel
def t106298 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t106298_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,0,0,3,2] [10] [] t106298 = true := by
  decide +kernel
def t106297 : CertTree := (.branch false t145921 [(2,t145922),(4,t145923),(7,t145924)])
theorem t106297_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,0,10,3,2] [] [] t106297 = true := by
  dsimp only [t106297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145921_ok,t145922_ok,t145923_ok,t145924_ok]
  decide +kernel
def t106296 : CertTree := (.branch false t145917 [(2,t145918),(4,t145919),(8,t145920)])
theorem t106296_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,10,0,3,2] [] [] t106296 = true := by
  dsimp only [t106296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145917_ok,t145918_ok,t145919_ok,t145920_ok]
  decide +kernel
def t106295 : CertTree := (.branch false t145913 [(2,t145914),(7,t145915),(8,t145916)])
theorem t106295_ok : checkTreeNode 12 85 11 [1,6,0,9,10,8,4,0,0,3,2] [] [] t106295 = true := by
  dsimp only [t106295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145913_ok,t145914_ok,t145915_ok,t145916_ok]
  decide +kernel
def t106294 : CertTree := (.branch false t145909 [(4,t145910),(7,t145911),(8,t145912)])
theorem t106294_ok : checkTreeNode 12 85 11 [1,6,10,9,0,8,4,0,0,3,2] [] [] t106294 = true := by
  dsimp only [t106294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145909_ok,t145910_ok,t145911_ok,t145912_ok]
  decide +kernel
def t106293 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106293_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,0,0,3,2] [10] [] t106293 = true := by
  decide +kernel
def t106292 : CertTree := (.conflictDup 1 3 8 11)
theorem t106292_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,0,10,3,2] [] [] t106292 = true := by
  decide +kernel
def t106291 : CertTree := (.branch false t145905 [(3,t145906),(4,t145907),(8,t145908)])
theorem t106291_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,10,0,3,2] [] [] t106291 = true := by
  dsimp only [t106291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145905_ok,t145906_ok,t145907_ok,t145908_ok]
  decide +kernel
def t106290 : CertTree := (.branch false t145901 [(3,t145902),(7,t145903),(8,t145904)])
theorem t106290_ok : checkTreeNode 12 85 11 [1,6,9,0,10,8,4,0,0,3,2] [] [] t106290 = true := by
  dsimp only [t106290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145901_ok,t145902_ok,t145903_ok,t145904_ok]
  decide +kernel
def t106289 : CertTree := (.branch false t145897 [(4,t145898),(7,t145899),(8,t145900)])
theorem t106289_ok : checkTreeNode 12 85 11 [1,6,9,10,0,8,4,0,0,3,2] [] [] t106289 = true := by
  dsimp only [t106289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145897_ok,t145898_ok,t145899_ok,t145900_ok]
  decide +kernel
def t106288 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t106288_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,0,0,3,2] [10] [] t106288 = true := by
  decide +kernel
def t106287 : CertTree := (.conflictDup 6 8 8 11)
theorem t106287_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,10,9,3,2] [] [] t106287 = true := by
  decide +kernel
def t106286 : CertTree := (.conflictDup 5 7 8 11)
theorem t106286_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,4,0,9,3,2] [] [] t106286 = true := by
  decide +kernel
def t106285 : CertTree := (.branch false t145893 [(2,t145894),(5,t145895),(7,t145896)])
theorem t106285_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,4,0,9,3,2] [] [] t106285 = true := by
  dsimp only [t106285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145893_ok,t145894_ok,t145895_ok,t145896_ok]
  decide +kernel
def t106284 : CertTree := (.branch false t145889 [(3,t145890),(5,t145891),(7,t145892)])
theorem t106284_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,4,0,9,3,2] [] [] t106284 = true := by
  dsimp only [t106284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145889_ok,t145890_ok,t145891_ok,t145892_ok]
  decide +kernel
def t106283 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t106283_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,0,9,3,2] [10] [] t106283 = true := by
  decide +kernel
def t106282 : CertTree := (.conflictDup 6 8 8 10)
theorem t106282_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,9,10,3,2] [] [] t106282 = true := by
  decide +kernel
def t106281 : CertTree := (.branch false t145885 [(2,t145886),(3,t145887),(8,t145888)])
theorem t106281_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,4,9,0,3,2] [] [] t106281 = true := by
  dsimp only [t106281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145885_ok,t145886_ok,t145887_ok,t145888_ok]
  decide +kernel
def t106280 : CertTree := (.branch false t145881 [(2,t145882),(5,t145883),(8,t145884)])
theorem t106280_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,4,9,0,3,2] [] [] t106280 = true := by
  dsimp only [t106280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145881_ok,t145882_ok,t145883_ok,t145884_ok]
  decide +kernel
def t106279 : CertTree := (.branch false t145877 [(3,t145878),(5,t145879),(8,t145880)])
theorem t106279_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,4,9,0,3,2] [] [] t106279 = true := by
  dsimp only [t106279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145877_ok,t145878_ok,t145879_ok,t145880_ok]
  decide +kernel
def t106278 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106278_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,9,0,3,2] [10] [] t106278 = true := by
  decide +kernel
def t106277 : CertTree := (.conflictDup 5 7 8 10)
theorem t106277_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,0,10,3,2] [] [] t106277 = true := by
  decide +kernel
def t106276 : CertTree := (.branch false t145873 [(2,t145874),(3,t145875),(8,t145876)])
theorem t106276_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,10,0,3,2] [] [] t106276 = true := by
  dsimp only [t106276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145873_ok,t145874_ok,t145875_ok,t145876_ok]
  decide +kernel
def t106275 : CertTree := (.branch false t145869 [(2,t145870),(7,t145871),(8,t145872)])
theorem t106275_ok : checkTreeNode 12 85 11 [1,6,0,10,8,9,4,0,0,3,2] [] [] t106275 = true := by
  dsimp only [t106275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145869_ok,t145870_ok,t145871_ok,t145872_ok]
  decide +kernel
def t106274 : CertTree := (.conflictDup 0 3 4 6)
theorem t106274_ok : checkTreeNode 12 85 11 [1,6,10,0,8,9,4,0,0,3,2] [] [] t106274 = true := by
  decide +kernel
def t106273 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t106273_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,0,0,3,2] [10] [] t106273 = true := by
  decide +kernel
def t106272 : CertTree := (.branch false t145865 [(2,t145866),(5,t145867),(7,t145868)])
theorem t106272_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,0,10,3,2] [] [] t106272 = true := by
  dsimp only [t106272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145865_ok,t145866_ok,t145867_ok,t145868_ok]
  decide +kernel
def t106271 : CertTree := (.branch false t145861 [(2,t145862),(5,t145863),(8,t145864)])
theorem t106271_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,10,0,3,2] [] [] t106271 = true := by
  dsimp only [t106271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145861_ok,t145862_ok,t145863_ok,t145864_ok]
  decide +kernel
def t106270 : CertTree := (.branch false t145857 [(2,t145858),(7,t145859),(8,t145860)])
theorem t106270_ok : checkTreeNode 12 85 11 [1,6,0,9,8,10,4,0,0,3,2] [] [] t106270 = true := by
  dsimp only [t106270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145857_ok,t145858_ok,t145859_ok,t145860_ok]
  decide +kernel
def t106269 : CertTree := (.conflictDup 0 3 3 5)
theorem t106269_ok : checkTreeNode 12 85 11 [1,6,10,9,8,0,4,0,0,3,2] [] [] t106269 = true := by
  decide +kernel
def t106268 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106268_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,0,0,3,2] [10] [] t106268 = true := by
  decide +kernel
def t106267 : CertTree := (.conflictDup 1 3 8 11)
theorem t106267_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,0,10,3,2] [] [] t106267 = true := by
  decide +kernel
def t106266 : CertTree := (.branch false t145853 [(3,t145854),(5,t145855),(8,t145856)])
theorem t106266_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,10,0,3,2] [] [] t106266 = true := by
  dsimp only [t106266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145853_ok,t145854_ok,t145855_ok,t145856_ok]
  decide +kernel
def t106265 : CertTree := (.branch false t145849 [(3,t145850),(7,t145851),(8,t145852)])
theorem t106265_ok : checkTreeNode 12 85 11 [1,6,9,0,8,10,4,0,0,3,2] [] [] t106265 = true := by
  dsimp only [t106265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145849_ok,t145850_ok,t145851_ok,t145852_ok]
  decide +kernel
def t106264 : CertTree := (.branch false t145845 [(5,t145846),(7,t145847),(8,t145848)])
theorem t106264_ok : checkTreeNode 12 85 11 [1,6,9,10,8,0,4,0,0,3,2] [] [] t106264 = true := by
  dsimp only [t106264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145845_ok,t145846_ok,t145847_ok,t145848_ok]
  decide +kernel
def t106263 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106263_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,0,0,3,2] [10] [] t106263 = true := by
  decide +kernel
def t68347 : CertTree := (.conflictDup 5 7 8 10)
theorem t68347_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,0,9,3,2] [] [] t68347 = true := by
  decide +kernel
def t68346 : CertTree := (.branch false t106303 [(2,t106304),(3,t106305),(4,t106306),(8,t106307)])
theorem t68346_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,9,0,3,2] [] [] t68346 = true := by
  dsimp only [t68346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106303_ok,t106304_ok,t106305_ok,t106306_ok,t106307_ok]
  decide +kernel
def t68345 : CertTree := (.branch false t106298 [(2,t106299),(3,t106300),(7,t106301),(8,t106302)])
theorem t68345_ok : checkTreeNode 12 85 10 [1,6,0,0,9,8,4,0,0,3,2] [] [] t68345 = true := by
  dsimp only [t68345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106298_ok,t106299_ok,t106300_ok,t106301_ok,t106302_ok]
  decide +kernel
def t68344 : CertTree := (.branch false t106293 [(2,t106294),(4,t106295),(7,t106296),(8,t106297)])
theorem t68344_ok : checkTreeNode 12 85 10 [1,6,0,9,0,8,4,0,0,3,2] [] [] t68344 = true := by
  dsimp only [t68344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106293_ok,t106294_ok,t106295_ok,t106296_ok,t106297_ok]
  decide +kernel
def t68343 : CertTree := (.branch false t106288 [(3,t106289),(4,t106290),(7,t106291),(8,t106292)])
theorem t68343_ok : checkTreeNode 12 85 10 [1,6,9,0,0,8,4,0,0,3,2] [] [] t68343 = true := by
  dsimp only [t68343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106288_ok,t106289_ok,t106290_ok,t106291_ok,t106292_ok]
  decide +kernel
def t68342 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t68342_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,0,0,3,2] [9] [] t68342 = true := by
  decide +kernel
def t68341 : CertTree := (.branch false t106283 [(2,t106284),(3,t106285),(5,t106286),(7,t106287)])
theorem t68341_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,0,9,3,2] [] [] t68341 = true := by
  dsimp only [t68341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106283_ok,t106284_ok,t106285_ok,t106286_ok,t106287_ok]
  decide +kernel
def t68340 : CertTree := (.branch false t106278 [(2,t106279),(3,t106280),(5,t106281),(8,t106282)])
theorem t68340_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,9,0,3,2] [] [] t68340 = true := by
  dsimp only [t68340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106278_ok,t106279_ok,t106280_ok,t106281_ok,t106282_ok]
  decide +kernel
def t68339 : CertTree := (.branch false t106273 [(2,t106274),(3,t106275),(7,t106276),(8,t106277)])
theorem t68339_ok : checkTreeNode 12 85 10 [1,6,0,0,8,9,4,0,0,3,2] [] [] t68339 = true := by
  dsimp only [t68339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106273_ok,t106274_ok,t106275_ok,t106276_ok,t106277_ok]
  decide +kernel
def t68338 : CertTree := (.branch false t106268 [(2,t106269),(5,t106270),(7,t106271),(8,t106272)])
theorem t68338_ok : checkTreeNode 12 85 10 [1,6,0,9,8,0,4,0,0,3,2] [] [] t68338 = true := by
  dsimp only [t68338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106268_ok,t106269_ok,t106270_ok,t106271_ok,t106272_ok]
  decide +kernel
def t68337 : CertTree := (.branch false t106263 [(3,t106264),(5,t106265),(7,t106266),(8,t106267)])
theorem t68337_ok : checkTreeNode 12 85 10 [1,6,9,0,8,0,4,0,0,3,2] [] [] t68337 = true := by
  dsimp only [t68337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106263_ok,t106264_ok,t106265_ok,t106266_ok,t106267_ok]
  decide +kernel
def t68336 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t68336_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,0,0,3,2] [9] [] t68336 = true := by
  decide +kernel
def t36692 : CertTree := (.branch false t68342 [(2,t68343),(3,t68344),(4,t68345),(7,t68346),(8,t68347)])
theorem t36692_ok : checkTreeNode 12 85 9 [1,6,0,0,0,8,4,0,0,3,2] [] [] t36692 = true := by
  dsimp only [t36692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68342_ok,t68343_ok,t68344_ok,t68345_ok,t68346_ok,t68347_ok]
  decide +kernel
def t36691 : CertTree := (.branch false t68336 [(2,t68337),(3,t68338),(5,t68339),(7,t68340),(8,t68341)])
theorem t36691_ok : checkTreeNode 12 85 9 [1,6,0,0,8,0,4,0,0,3,2] [] [] t36691 = true := by
  dsimp only [t36691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68336_ok,t68337_ok,t68338_ok,t68339_ok,t68340_ok,t68341_ok]
  decide +kernel
end Pure12L85
