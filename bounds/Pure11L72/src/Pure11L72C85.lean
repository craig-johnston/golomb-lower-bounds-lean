import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228620 : CertTree := (.conflictDup 0 4 6 10)
theorem t228620_ok : checkTreeNode 11 72 17 [1,8,14,10,2,3,16,6,7,4] [] [] t228620 = true := by
  decide +kernel
def t228619 : CertTree := (.dual 1 [] [])
theorem t228619_ok : checkTreeNode 11 72 17 [1,8,14,10,2,3,0,6,7,4] [16] [] t228619 = true := by
  decide +kernel
def t226090 : CertTree := (.branch false t228619 [(6,t228620)])
theorem t226090_ok : checkTreeNode 11 72 16 [1,8,14,10,2,3,0,6,7,4] [] [] t226090 = true := by
  dsimp only [t226090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228619_ok,t228620_ok]
  decide +kernel
def t220886 : CertTree := (.conflictDup 5 7 7 10)
theorem t220886_ok : checkTreeNode 11 72 15 [1,8,0,10,2,3,14,6,7,4] [] [] t220886 = true := by
  decide +kernel
def t220885 : CertTree := (.advance 3 6 t226090)
theorem t220885_ok : checkTreeNode 11 72 15 [1,8,14,10,2,3,0,6,7,4] [] [] t220885 = true := by
  dsimp only [t220885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226090_ok]
  decide +kernel
def t220884 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220884_ok : checkTreeNode 11 72 15 [1,8,0,10,2,3,0,6,7,4] [14] [] t220884 = true := by
  decide +kernel
def t208978 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t208978_ok : checkTreeNode 11 72 14 [1,7,0,13,2,3,9,11,6,4] [] [] t208978 = true := by
  decide +kernel
def t208977 : CertTree := (.conflictDup 0 3 7 10)
theorem t208977_ok : checkTreeNode 11 72 14 [1,7,13,0,2,3,9,11,6,4] [] [] t208977 = true := by
  decide +kernel
def t208976 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t208976_ok : checkTreeNode 11 72 14 [1,7,0,0,2,3,9,11,6,4] [13] [] t208976 = true := by
  decide +kernel
def t208975 : CertTree := (.conflictDup 0 3 7 9)
theorem t208975_ok : checkTreeNode 11 72 14 [1,7,11,0,2,3,9,13,6,4] [] [] t208975 = true := by
  decide +kernel
def t208974 : CertTree := (.conflictDup 1 3 3 6)
theorem t208974_ok : checkTreeNode 11 72 14 [1,7,11,13,2,3,9,0,6,4] [] [] t208974 = true := by
  decide +kernel
def t208973 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t208973_ok : checkTreeNode 11 72 14 [1,7,11,0,2,3,9,0,6,4] [13] [] t208973 = true := by
  decide +kernel
def t208972 : CertTree := (.branch false t220884 [(2,t220885),(6,t220886)])
theorem t208972_ok : checkTreeNode 11 72 14 [1,8,0,10,2,3,0,6,7,4] [] [] t208972 = true := by
  dsimp only [t208972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220884_ok,t220885_ok,t220886_ok]
  decide +kernel
def t208971 : CertTree := (.conflictDup 4 7 7 9)
theorem t208971_ok : checkTreeNode 11 72 14 [1,6,0,9,2,3,13,10,8,4] [] [] t208971 = true := by
  decide +kernel
def t208970 : CertTree := (.conflictDup 2 4 7 10)
theorem t208970_ok : checkTreeNode 11 72 14 [1,6,13,9,2,3,0,10,8,4] [] [] t208970 = true := by
  decide +kernel
def t208969 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t208969_ok : checkTreeNode 11 72 14 [1,6,0,9,2,3,0,10,8,4] [13] [] t208969 = true := by
  decide +kernel
def t186275 : CertTree := (.conflictDup 4 7 7 10)
theorem t186275_ok : checkTreeNode 11 72 13 [1,8,11,0,2,3,12,7,6,4] [] [] t186275 = true := by
  decide +kernel
def t186274 : CertTree := (.conflictDup 3 6 7 10)
theorem t186274_ok : checkTreeNode 11 72 13 [1,8,11,12,2,3,0,7,6,4] [] [] t186274 = true := by
  decide +kernel
def t186273 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t186273_ok : checkTreeNode 11 72 13 [1,8,11,0,2,3,0,7,6,4] [12] [] t186273 = true := by
  decide +kernel
def t186272 : CertTree := (.conflictDup 4 7 7 9)
theorem t186272_ok : checkTreeNode 11 72 13 [1,8,7,0,2,3,12,11,6,4] [] [] t186272 = true := by
  decide +kernel
def t186271 : CertTree := (.conflictDup 2 5 7 10)
theorem t186271_ok : checkTreeNode 11 72 13 [1,8,7,12,2,3,0,11,6,4] [] [] t186271 = true := by
  decide +kernel
def t186270 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t186270_ok : checkTreeNode 11 72 13 [1,8,7,0,2,3,0,11,6,4] [12] [] t186270 = true := by
  decide +kernel
def t186269 : CertTree := (.conflictDup 3 5 5 7)
theorem t186269_ok : checkTreeNode 11 72 13 [1,7,0,12,2,3,11,9,6,4] [] [] t186269 = true := by
  decide +kernel
def t186268 : CertTree := (.conflictDup 1 3 7 10)
theorem t186268_ok : checkTreeNode 11 72 13 [1,7,12,0,2,3,11,9,6,4] [] [] t186268 = true := by
  decide +kernel
def t186267 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186267_ok : checkTreeNode 11 72 13 [1,7,0,0,2,3,11,9,6,4] [12] [] t186267 = true := by
  decide +kernel
def t186266 : CertTree := (.conflictDup 5 7 7 9)
theorem t186266_ok : checkTreeNode 11 72 13 [1,7,0,11,2,3,12,9,6,4] [] [] t186266 = true := by
  decide +kernel
def t186265 : CertTree := (.conflictDup 1 3 7 10)
theorem t186265_ok : checkTreeNode 11 72 13 [1,7,12,11,2,3,0,9,6,4] [] [] t186265 = true := by
  decide +kernel
def t186264 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t186264_ok : checkTreeNode 11 72 13 [1,7,0,11,2,3,0,9,6,4] [12] [] t186264 = true := by
  decide +kernel
def t186263 : CertTree := (.branch false t208976 [(2,t208977),(3,t208978)])
theorem t186263_ok : checkTreeNode 11 72 13 [1,7,0,0,2,3,9,11,6,4] [] [] t186263 = true := by
  dsimp only [t186263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208976_ok,t208977_ok,t208978_ok]
  decide +kernel
def t186262 : CertTree := (.branch false t208973 [(3,t208974),(7,t208975)])
theorem t186262_ok : checkTreeNode 11 72 13 [1,7,11,0,2,3,9,0,6,4] [] [] t186262 = true := by
  dsimp only [t186262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208973_ok,t208974_ok,t208975_ok]
  decide +kernel
def t186261 : CertTree := (.advance 7 9 t208972)
theorem t186261_ok : checkTreeNode 11 72 13 [1,8,0,10,2,3,0,6,7,4] [] [] t186261 = true := by
  dsimp only [t186261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208972_ok]
  decide +kernel
def t186260 : CertTree := (.conflictDup 4 7 7 10)
theorem t186260_ok : checkTreeNode 11 72 13 [1,8,10,0,2,3,12,6,7,4] [] [] t186260 = true := by
  decide +kernel
def t186259 : CertTree := (.conflictDup 3 6 7 10)
theorem t186259_ok : checkTreeNode 11 72 13 [1,8,10,12,2,3,0,6,7,4] [] [] t186259 = true := by
  decide +kernel
def t186258 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t186258_ok : checkTreeNode 11 72 13 [1,8,10,0,2,3,0,6,7,4] [12] [] t186258 = true := by
  decide +kernel
def t186257 : CertTree := (.conflictDup 4 7 7 9)
theorem t186257_ok : checkTreeNode 11 72 13 [1,8,6,0,2,3,12,10,7,4] [] [] t186257 = true := by
  decide +kernel
def t186256 : CertTree := (.conflictDup 3 6 7 9)
theorem t186256_ok : checkTreeNode 11 72 13 [1,8,6,12,2,3,0,10,7,4] [] [] t186256 = true := by
  decide +kernel
def t186255 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t186255_ok : checkTreeNode 11 72 13 [1,8,6,0,2,3,0,10,7,4] [12] [] t186255 = true := by
  decide +kernel
def t186254 : CertTree := (.branch false t208969 [(2,t208970),(6,t208971)])
theorem t186254_ok : checkTreeNode 11 72 13 [1,6,0,9,2,3,0,10,8,4] [] [] t186254 = true := by
  dsimp only [t186254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208969_ok,t208970_ok,t208971_ok]
  decide +kernel
def t154939 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t154939_ok : checkTreeNode 11 72 12 [1,8,0,0,2,3,11,7,6,4] [] [] t154939 = true := by
  decide +kernel
def t154938 : CertTree := (.conflictDup 3 5 7 9)
theorem t154938_ok : checkTreeNode 11 72 12 [1,8,0,11,2,3,0,7,6,4] [] [] t154938 = true := by
  decide +kernel
def t154937 : CertTree := (.branch false t186273 [(3,t186274),(6,t186275)])
theorem t154937_ok : checkTreeNode 11 72 12 [1,8,11,0,2,3,0,7,6,4] [] [] t154937 = true := by
  dsimp only [t154937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186273_ok,t186274_ok,t186275_ok]
  decide +kernel
def t154936 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t154936_ok : checkTreeNode 11 72 12 [1,8,0,0,2,3,0,7,6,4] [11] [] t154936 = true := by
  decide +kernel
def t154935 : CertTree := (.branch false t186270 [(3,t186271),(6,t186272)])
theorem t154935_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,0,11,6,4] [] [] t154935 = true := by
  dsimp only [t154935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186270_ok,t186271_ok,t186272_ok]
  decide +kernel
def t154934 : CertTree := (.conflictDup 0 3 4 7)
theorem t154934_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,11,0,6,4] [] [] t154934 = true := by
  decide +kernel
def t154933 : CertTree := (.conflictDup 0 3 3 6)
theorem t154933_ok : checkTreeNode 11 72 12 [1,8,7,11,2,3,0,0,6,4] [] [] t154933 = true := by
  decide +kernel
def t154932 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t154932_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,0,0,6,4] [11] [] t154932 = true := by
  decide +kernel
def t154931 : CertTree := (.branch false t186267 [(2,t186268),(3,t186269)])
theorem t154931_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,11,9,6,4] [] [] t154931 = true := by
  dsimp only [t154931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186267_ok,t186268_ok,t186269_ok]
  decide +kernel
def t154930 : CertTree := (.branch false t186264 [(2,t186265),(6,t186266)])
theorem t154930_ok : checkTreeNode 11 72 12 [1,7,0,11,2,3,0,9,6,4] [] [] t154930 = true := by
  dsimp only [t154930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186264_ok,t186265_ok,t186266_ok]
  decide +kernel
def t154929 : CertTree := (.conflictDup 0 3 7 10)
theorem t154929_ok : checkTreeNode 11 72 12 [1,7,11,0,2,3,0,9,6,4] [] [] t154929 = true := by
  decide +kernel
def t154928 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t154928_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,0,9,6,4] [11] [] t154928 = true := by
  decide +kernel
def t154927 : CertTree := (.advance 5 7 t186263)
theorem t154927_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,9,11,6,4] [] [] t154927 = true := by
  dsimp only [t154927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186263_ok]
  decide +kernel
def t154926 : CertTree := (.dual 5003 [(278,p 0x15290714830a4144a083c618830c2),(1111,p 0x842018c6)] [])
theorem t154926_ok : checkTreeNode 11 72 12 [1,7,0,11,2,3,9,0,6,4] [] [] t154926 = true := by
  decide +kernel
def t154925 : CertTree := (.advance 5 7 t186262)
theorem t154925_ok : checkTreeNode 11 72 12 [1,7,11,0,2,3,9,0,6,4] [] [] t154925 = true := by
  dsimp only [t154925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186262_ok]
  decide +kernel
def t154924 : CertTree := (.dual 2 [(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t154924_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,9,0,6,4] [11] [] t154924 = true := by
  decide +kernel
def t154923 : CertTree := (.conflictDup 0 3 7 9)
theorem t154923_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,0,11,6,4] [] [] t154923 = true := by
  decide +kernel
def t154922 : CertTree := (.conflictDup 1 3 4 7)
theorem t154922_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,11,0,6,4] [] [] t154922 = true := by
  decide +kernel
def t154921 : CertTree := (.conflictDup 1 3 3 6)
theorem t154921_ok : checkTreeNode 11 72 12 [1,7,9,11,2,3,0,0,6,4] [] [] t154921 = true := by
  decide +kernel
def t154920 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t154920_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,0,0,6,4] [11] [] t154920 = true := by
  decide +kernel
def t154919 : CertTree := (.advance 3 5 t186261)
theorem t154919_ok : checkTreeNode 11 72 12 [1,8,0,10,2,3,0,6,7,4] [] [] t154919 = true := by
  dsimp only [t154919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186261_ok]
  decide +kernel
def t154918 : CertTree := (.branch false t186258 [(3,t186259),(6,t186260)])
theorem t154918_ok : checkTreeNode 11 72 12 [1,8,10,0,2,3,0,6,7,4] [] [] t154918 = true := by
  dsimp only [t154918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186258_ok,t186259_ok,t186260_ok]
  decide +kernel
def t154917 : CertTree := (.conflictDup 5 7 7 9)
theorem t154917_ok : checkTreeNode 11 72 12 [1,9,7,0,2,3,11,6,8,4] [] [] t154917 = true := by
  decide +kernel
def t154916 : CertTree := (.conflictDup 2 4 7 10)
theorem t154916_ok : checkTreeNode 11 72 12 [1,9,7,11,2,3,0,6,8,4] [] [] t154916 = true := by
  decide +kernel
def t154915 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t154915_ok : checkTreeNode 11 72 12 [1,9,7,0,2,3,0,6,8,4] [11] [] t154915 = true := by
  decide +kernel
def t154914 : CertTree := (.conflictDup 1 3 6 8)
theorem t154914_ok : checkTreeNode 11 72 12 [1,7,10,0,2,3,11,6,9,4] [] [] t154914 = true := by
  decide +kernel
def t154913 : CertTree := (.conflictDup 3 5 8 10)
theorem t154913_ok : checkTreeNode 11 72 12 [1,7,10,11,2,3,0,6,9,4] [] [] t154913 = true := by
  decide +kernel
def t154912 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t154912_ok : checkTreeNode 11 72 12 [1,7,10,0,2,3,0,6,9,4] [11] [] t154912 = true := by
  decide +kernel
def t154911 : CertTree := (.branch false t186255 [(3,t186256),(6,t186257)])
theorem t154911_ok : checkTreeNode 11 72 12 [1,8,6,0,2,3,0,10,7,4] [] [] t154911 = true := by
  dsimp only [t154911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186255_ok,t186256_ok,t186257_ok]
  decide +kernel
def t154910 : CertTree := (.conflictDup 3 5 5 7)
theorem t154910_ok : checkTreeNode 11 72 12 [1,6,0,11,2,3,10,9,8,4] [] [] t154910 = true := by
  decide +kernel
def t154909 : CertTree := (.conflictDup 1 3 7 9)
theorem t154909_ok : checkTreeNode 11 72 12 [1,6,11,0,2,3,10,9,8,4] [] [] t154909 = true := by
  decide +kernel
def t154908 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t154908_ok : checkTreeNode 11 72 12 [1,6,0,0,2,3,10,9,8,4] [11] [] t154908 = true := by
  decide +kernel
def t154907 : CertTree := (.advance 8 10 t186254)
theorem t154907_ok : checkTreeNode 11 72 12 [1,6,0,9,2,3,0,10,8,4] [] [] t154907 = true := by
  dsimp only [t154907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186254_ok]
  decide +kernel
def t154906 : CertTree := (.conflictDup 0 3 4 7)
theorem t154906_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,11,10,8,4] [] [] t154906 = true := by
  decide +kernel
def t154905 : CertTree := (.conflictDup 2 5 7 10)
theorem t154905_ok : checkTreeNode 11 72 12 [1,6,9,11,2,3,0,10,8,4] [] [] t154905 = true := by
  decide +kernel
def t154904 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t154904_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,0,10,8,4] [11] [] t154904 = true := by
  decide +kernel
def t154903 : CertTree := (.dual 2 [(2,p 0x18c6)] [])
theorem t154903_ok : checkTreeNode 11 72 12 [1,6,0,10,2,3,11,8,9,4] [] [] t154903 = true := by
  decide +kernel
def t154902 : CertTree := (.conflictDup 2 4 7 10)
theorem t154902_ok : checkTreeNode 11 72 12 [1,6,11,10,2,3,0,8,9,4] [] [] t154902 = true := by
  decide +kernel
def t154901 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t154901_ok : checkTreeNode 11 72 12 [1,6,0,10,2,3,0,8,9,4] [11] [] t154901 = true := by
  decide +kernel
def t154900 : CertTree := (.conflictDup 5 7 8 10)
theorem t154900_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,11,8,10,4] [] [] t154900 = true := by
  decide +kernel
def t154899 : CertTree := (.conflictDup 2 5 7 10)
theorem t154899_ok : checkTreeNode 11 72 12 [1,6,9,11,2,3,0,8,10,4] [] [] t154899 = true := by
  decide +kernel
def t154898 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] [])
theorem t154898_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,0,8,10,4] [11] [] t154898 = true := by
  decide +kernel
def t154897 : CertTree := (.conflictDup 1 3 5 7)
theorem t154897_ok : checkTreeNode 11 72 12 [1,6,8,0,2,3,11,10,9,4] [] [] t154897 = true := by
  decide +kernel
def t154896 : CertTree := (.conflictDup 3 5 8 10)
theorem t154896_ok : checkTreeNode 11 72 12 [1,6,8,11,2,3,0,10,9,4] [] [] t154896 = true := by
  decide +kernel
def t154895 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] [])
theorem t154895_ok : checkTreeNode 11 72 12 [1,6,8,0,2,3,0,10,9,4] [11] [] t154895 = true := by
  decide +kernel
def t117338 : CertTree := (.branch false t154936 [(2,t154937),(3,t154938),(6,t154939)])
theorem t117338_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,0,7,6,4] [] [] t117338 = true := by
  dsimp only [t117338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154936_ok,t154937_ok,t154938_ok,t154939_ok]
  decide +kernel
def t117337 : CertTree := (.branch false t154932 [(3,t154933),(6,t154934),(7,t154935)])
theorem t117337_ok : checkTreeNode 11 72 11 [1,8,7,0,2,3,0,0,6,4] [] [] t117337 = true := by
  dsimp only [t117337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154932_ok,t154933_ok,t154934_ok,t154935_ok]
  decide +kernel
def t117336 : CertTree := (.branch false t154928 [(2,t154929),(3,t154930),(6,t154931)])
theorem t117336_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,0,9,6,4] [] [] t117336 = true := by
  dsimp only [t117336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154928_ok,t154929_ok,t154930_ok,t154931_ok]
  decide +kernel
def t117335 : CertTree := (.branch false t154924 [(2,t154925),(3,t154926),(7,t154927)])
theorem t117335_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,9,0,6,4] [] [] t117335 = true := by
  dsimp only [t117335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154924_ok,t154925_ok,t154926_ok,t154927_ok]
  decide +kernel
def t117334 : CertTree := (.branch false t154920 [(3,t154921),(6,t154922),(7,t154923)])
theorem t117334_ok : checkTreeNode 11 72 11 [1,7,9,0,2,3,0,0,6,4] [] [] t117334 = true := by
  dsimp only [t117334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154920_ok,t154921_ok,t154922_ok,t154923_ok]
  decide +kernel
def t117333 : CertTree := (.conflictDup 5 7 7 9)
theorem t117333_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,10,6,7,4] [] [] t117333 = true := by
  decide +kernel
def t117332 : CertTree := (.advance 8 10 t154919)
theorem t117332_ok : checkTreeNode 11 72 11 [1,8,0,10,2,3,0,6,7,4] [] [] t117332 = true := by
  dsimp only [t117332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154919_ok]
  decide +kernel
def t117331 : CertTree := (.advance 8 10 t154918)
theorem t117331_ok : checkTreeNode 11 72 11 [1,8,10,0,2,3,0,6,7,4] [] [] t117331 = true := by
  dsimp only [t117331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154918_ok]
  decide +kernel
def t117330 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t117330_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,0,6,7,4] [10] [] t117330 = true := by
  decide +kernel
def t117329 : CertTree := (.branch false t154915 [(3,t154916),(6,t154917)])
theorem t117329_ok : checkTreeNode 11 72 11 [1,9,7,0,2,3,0,6,8,4] [] [] t117329 = true := by
  dsimp only [t117329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154915_ok,t154916_ok,t154917_ok]
  decide +kernel
def t117328 : CertTree := (.conflictDup 0 3 7 9)
theorem t117328_ok : checkTreeNode 11 72 11 [1,8,7,0,2,3,0,6,10,4] [] [] t117328 = true := by
  decide +kernel
def t117327 : CertTree := (.conflictDup 0 3 6 8)
theorem t117327_ok : checkTreeNode 11 72 11 [1,8,7,0,2,3,10,6,0,4] [] [] t117327 = true := by
  decide +kernel
def t117326 : CertTree := (.conflictDup 1 3 3 6)
theorem t117326_ok : checkTreeNode 11 72 11 [1,8,7,10,2,3,0,6,0,4] [] [] t117326 = true := by
  decide +kernel
def t117325 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117325_ok : checkTreeNode 11 72 11 [1,8,7,0,2,3,0,6,0,4] [10] [] t117325 = true := by
  decide +kernel
def t117324 : CertTree := (.conflictDup 5 7 8 10)
theorem t117324_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,10,6,9,4] [] [] t117324 = true := by
  decide +kernel
def t117323 : CertTree := (.conflictDup 3 6 7 9)
theorem t117323_ok : checkTreeNode 11 72 11 [1,7,0,10,2,3,0,6,9,4] [] [] t117323 = true := by
  decide +kernel
def t117322 : CertTree := (.branch false t154912 [(3,t154913),(6,t154914)])
theorem t117322_ok : checkTreeNode 11 72 11 [1,7,10,0,2,3,0,6,9,4] [] [] t117322 = true := by
  dsimp only [t117322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154912_ok,t154913_ok,t154914_ok]
  decide +kernel
def t117321 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t117321_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,0,6,9,4] [10] [] t117321 = true := by
  decide +kernel
def t117320 : CertTree := (.conflictDup 3 6 8 10)
theorem t117320_ok : checkTreeNode 11 72 11 [1,7,0,9,2,3,0,6,10,4] [] [] t117320 = true := by
  decide +kernel
def t117319 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t117319_ok : checkTreeNode 11 72 11 [1,7,0,9,2,3,10,6,0,4] [] [] t117319 = true := by
  decide +kernel
def t117318 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8)] [])
theorem t117318_ok : checkTreeNode 11 72 11 [1,7,10,9,2,3,0,6,0,4] [] [] t117318 = true := by
  decide +kernel
def t117317 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117317_ok : checkTreeNode 11 72 11 [1,7,0,9,2,3,0,6,0,4] [10] [] t117317 = true := by
  decide +kernel
def t117316 : CertTree := (.conflictDup 1 3 7 9)
theorem t117316_ok : checkTreeNode 11 72 11 [1,7,9,0,2,3,0,6,10,4] [] [] t117316 = true := by
  decide +kernel
def t117315 : CertTree := (.conflictDup 1 3 6 8)
theorem t117315_ok : checkTreeNode 11 72 11 [1,7,9,0,2,3,10,6,0,4] [] [] t117315 = true := by
  decide +kernel
def t117314 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8)] [])
theorem t117314_ok : checkTreeNode 11 72 11 [1,7,9,10,2,3,0,6,0,4] [] [] t117314 = true := by
  decide +kernel
def t117313 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117313_ok : checkTreeNode 11 72 11 [1,7,9,0,2,3,0,6,0,4] [10] [] t117313 = true := by
  decide +kernel
def t117312 : CertTree := (.advance 8 10 t154911)
theorem t117312_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,10,7,4] [] [] t117312 = true := by
  dsimp only [t117312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154911_ok]
  decide +kernel
def t117311 : CertTree := (.conflictDup 0 3 4 7)
theorem t117311_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,10,0,7,4] [] [] t117311 = true := by
  decide +kernel
def t117310 : CertTree := (.conflictDup 0 3 3 6)
theorem t117310_ok : checkTreeNode 11 72 11 [1,8,6,10,2,3,0,0,7,4] [] [] t117310 = true := by
  decide +kernel
def t117309 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t117309_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,0,7,4] [10] [] t117309 = true := by
  decide +kernel
def t117308 : CertTree := (.conflictDup 1 3 8 10)
theorem t117308_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,7,10,4] [] [] t117308 = true := by
  decide +kernel
def t117307 : CertTree := (.conflictDup 0 3 4 7)
theorem t117307_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,10,7,0,4] [] [] t117307 = true := by
  decide +kernel
def t117306 : CertTree := (.conflictDup 0 3 3 6)
theorem t117306_ok : checkTreeNode 11 72 11 [1,8,6,10,2,3,0,7,0,4] [] [] t117306 = true := by
  decide +kernel
def t117305 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117305_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,7,0,4] [10] [] t117305 = true := by
  decide +kernel
def t117304 : CertTree := (.conflictDup 0 3 8 10)
theorem t117304_ok : checkTreeNode 11 72 11 [1,7,6,0,2,3,0,9,10,4] [] [] t117304 = true := by
  decide +kernel
def t117303 : CertTree := (.conflictDup 1 3 5 7)
theorem t117303_ok : checkTreeNode 11 72 11 [1,7,6,0,2,3,10,9,0,4] [] [] t117303 = true := by
  decide +kernel
def t117302 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t117302_ok : checkTreeNode 11 72 11 [1,7,6,10,2,3,0,9,0,4] [] [] t117302 = true := by
  decide +kernel
def t117301 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117301_ok : checkTreeNode 11 72 11 [1,7,6,0,2,3,0,9,0,4] [10] [] t117301 = true := by
  decide +kernel
def t117300 : CertTree := (.branch false t154908 [(2,t154909),(3,t154910)])
theorem t117300_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,10,9,8,4] [] [] t117300 = true := by
  dsimp only [t117300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154908_ok,t154909_ok,t154910_ok]
  decide +kernel
def t117299 : CertTree := (.conflictDup 3 5 8 10)
theorem t117299_ok : checkTreeNode 11 72 11 [1,6,0,10,2,3,0,9,8,4] [] [] t117299 = true := by
  decide +kernel
def t117298 : CertTree := (.conflictDup 0 3 7 9)
theorem t117298_ok : checkTreeNode 11 72 11 [1,6,10,0,2,3,0,9,8,4] [] [] t117298 = true := by
  decide +kernel
def t117297 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t117297_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,0,9,8,4] [10] [] t117297 = true := by
  decide +kernel
def t117296 : CertTree := (.advance 3 5 t154907)
theorem t117296_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,0,10,8,4] [] [] t117296 = true := by
  dsimp only [t117296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154907_ok]
  decide +kernel
def t117295 : CertTree := (.dual 10004 [(667,p 0x15290714830a41442083c618830c2),(1333,p 0x842018c6)] [])
theorem t117295_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,10,0,8,4] [] [] t117295 = true := by
  decide +kernel
def t117294 : CertTree := (.dual 10003 [(1429,p 0x2a890730839439c8),(1428,p 0x4210)] [])
theorem t117294_ok : checkTreeNode 11 72 11 [1,6,10,9,2,3,0,0,8,4] [] [] t117294 = true := by
  decide +kernel
def t117293 : CertTree := (.dual 10005 [(667,p 0x2aa94730a39441c83c618830c2),(1333,p 0x842018c6)] [])
theorem t117293_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,0,0,8,4] [10] [] t117293 = true := by
  decide +kernel
def t117292 : CertTree := (.branch false t154904 [(3,t154905),(6,t154906)])
theorem t117292_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,10,8,4] [] [] t117292 = true := by
  dsimp only [t117292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154904_ok,t154905_ok,t154906_ok]
  decide +kernel
def t117291 : CertTree := (.conflictDup 1 3 4 7)
theorem t117291_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,10,0,8,4] [] [] t117291 = true := by
  decide +kernel
def t117290 : CertTree := (.conflictDup 3 5 8 10)
theorem t117290_ok : checkTreeNode 11 72 11 [1,6,9,10,2,3,0,0,8,4] [] [] t117290 = true := by
  decide +kernel
def t117289 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t117289_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,0,8,4] [10] [] t117289 = true := by
  decide +kernel
def t117288 : CertTree := (.conflictDup 5 7 8 10)
theorem t117288_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,10,8,9,4] [] [] t117288 = true := by
  decide +kernel
def t117287 : CertTree := (.branch false t154901 [(2,t154902),(6,t154903)])
theorem t117287_ok : checkTreeNode 11 72 11 [1,6,0,10,2,3,0,8,9,4] [] [] t117287 = true := by
  dsimp only [t117287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154901_ok,t154902_ok,t154903_ok]
  decide +kernel
def t117286 : CertTree := (.conflictDup 0 3 7 9)
theorem t117286_ok : checkTreeNode 11 72 11 [1,6,10,0,2,3,0,8,9,4] [] [] t117286 = true := by
  decide +kernel
def t117285 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t117285_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,0,8,9,4] [10] [] t117285 = true := by
  decide +kernel
def t117284 : CertTree := (.conflictDup 4 7 8 10)
theorem t117284_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,9,8,10,4] [] [] t117284 = true := by
  decide +kernel
def t117283 : CertTree := (.conflictDup 3 5 5 7)
theorem t117283_ok : checkTreeNode 11 72 11 [1,6,0,10,2,3,9,8,0,4] [] [] t117283 = true := by
  decide +kernel
def t117282 : CertTree := (.conflictDup 0 3 6 8)
theorem t117282_ok : checkTreeNode 11 72 11 [1,6,10,0,2,3,9,8,0,4] [] [] t117282 = true := by
  decide +kernel
def t117281 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117281_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,9,8,0,4] [10] [] t117281 = true := by
  decide +kernel
def t117280 : CertTree := (.conflictDup 3 6 8 10)
theorem t117280_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,0,8,10,4] [] [] t117280 = true := by
  decide +kernel
def t117279 : CertTree := (.dual 10005 [(667,p 0x15292814938a498524a3c718838c2),(3333,p 0x4a52)] [])
theorem t117279_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,10,8,0,4] [] [] t117279 = true := by
  decide +kernel
def t117278 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c8),(4,p 0x4a52)] [])
theorem t117278_ok : checkTreeNode 11 72 11 [1,6,10,9,2,3,0,8,0,4] [] [] t117278 = true := by
  decide +kernel
def t117277 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117277_ok : checkTreeNode 11 72 11 [1,6,0,9,2,3,0,8,0,4] [10] [] t117277 = true := by
  decide +kernel
def t117276 : CertTree := (.branch false t154898 [(3,t154899),(6,t154900)])
theorem t117276_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,8,10,4] [] [] t117276 = true := by
  dsimp only [t117276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154898_ok,t154899_ok,t154900_ok]
  decide +kernel
def t117275 : CertTree := (.conflictDup 1 3 4 7)
theorem t117275_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,10,8,0,4] [] [] t117275 = true := by
  decide +kernel
def t117274 : CertTree := (.conflictDup 1 3 3 6)
theorem t117274_ok : checkTreeNode 11 72 11 [1,6,9,10,2,3,0,8,0,4] [] [] t117274 = true := by
  decide +kernel
def t117273 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117273_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,8,0,4] [10] [] t117273 = true := by
  decide +kernel
def t117272 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t117272_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,8,0,10,4] [] [] t117272 = true := by
  decide +kernel
def t117271 : CertTree := (.dual 10005 [(667,p 0x2a5250292714930a49488e41862083102),(3333,p 0x4a52)] [])
theorem t117271_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,8,10,0,4] [] [] t117271 = true := by
  decide +kernel
def t117270 : CertTree := (.conflictDup 1 3 3 6)
theorem t117270_ok : checkTreeNode 11 72 11 [1,6,9,10,2,3,8,0,0,4] [] [] t117270 = true := by
  decide +kernel
def t117269 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t117269_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,8,0,0,4] [10] [] t117269 = true := by
  decide +kernel
def t117268 : CertTree := (.branch false t154895 [(3,t154896),(6,t154897)])
theorem t117268_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,0,10,9,4] [] [] t117268 = true := by
  dsimp only [t117268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154895_ok,t154896_ok,t154897_ok]
  decide +kernel
def t117267 : CertTree := (.conflictDup 5 7 8 10)
theorem t117267_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,10,0,9,4] [] [] t117267 = true := by
  decide +kernel
def t117266 : CertTree := (.conflictDup 0 3 3 6)
theorem t117266_ok : checkTreeNode 11 72 11 [1,6,8,10,2,3,0,0,9,4] [] [] t117266 = true := by
  decide +kernel
def t117265 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t117265_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,0,0,9,4] [10] [] t117265 = true := by
  decide +kernel
def t117264 : CertTree := (.conflictDup 1 3 8 10)
theorem t117264_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,0,9,10,4] [] [] t117264 = true := by
  decide +kernel
def t117263 : CertTree := (.conflictDup 0 3 4 7)
theorem t117263_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,10,9,0,4] [] [] t117263 = true := by
  decide +kernel
def t117262 : CertTree := (.conflictDup 0 3 3 6)
theorem t117262_ok : checkTreeNode 11 72 11 [1,6,8,10,2,3,0,9,0,4] [] [] t117262 = true := by
  decide +kernel
def t117261 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117261_ok : checkTreeNode 11 72 11 [1,6,8,0,2,3,0,9,0,4] [10] [] t117261 = true := by
  decide +kernel
def t78841 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78841_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,9,7,6,4] [] [] t78841 = true := by
  decide +kernel
def t78840 : CertTree := (.conflictDup 2 4 7 10)
theorem t78840_ok : checkTreeNode 11 72 10 [1,0,8,9,2,3,0,7,6,4] [] [] t78840 = true := by
  decide +kernel
def t78839 : CertTree := (.conflictDup 0 2 8 10)
theorem t78839_ok : checkTreeNode 11 72 10 [1,9,8,0,2,3,0,7,6,4] [] [] t78839 = true := by
  decide +kernel
def t78838 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78838_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,0,7,6,4] [9] [] t78838 = true := by
  decide +kernel
def t78837 : CertTree := (.advance 8 10 t117338)
theorem t78837_ok : checkTreeNode 11 72 10 [1,8,0,0,2,3,0,7,6,4] [] [] t78837 = true := by
  dsimp only [t78837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117338_ok]
  decide +kernel
def t78836 : CertTree := (.conflictDup 4 7 7 9)
theorem t78836_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,9,8,6,4] [] [] t78836 = true := by
  decide +kernel
def t78835 : CertTree := (.conflictDup 2 5 7 10)
theorem t78835_ok : checkTreeNode 11 72 10 [1,0,7,9,2,3,0,8,6,4] [] [] t78835 = true := by
  decide +kernel
def t78834 : CertTree := (.conflictDup 0 2 8 10)
theorem t78834_ok : checkTreeNode 11 72 10 [1,9,7,0,2,3,0,8,6,4] [] [] t78834 = true := by
  decide +kernel
def t78833 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t78833_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,0,8,6,4] [9] [] t78833 = true := by
  decide +kernel
def t78832 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t78832_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,8,9,6,4] [] [] t78832 = true := by
  decide +kernel
def t78831 : CertTree := (.conflictDup 3 5 5 7)
theorem t78831_ok : checkTreeNode 11 72 10 [1,0,7,9,2,3,8,0,6,4] [] [] t78831 = true := by
  decide +kernel
def t78830 : CertTree := (.conflictDup 0 2 8 10)
theorem t78830_ok : checkTreeNode 11 72 10 [1,9,7,0,2,3,8,0,6,4] [] [] t78830 = true := by
  decide +kernel
def t78829 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t78829_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,8,0,6,4] [9] [] t78829 = true := by
  decide +kernel
def t78828 : CertTree := (.advance 8 10 t117337)
theorem t78828_ok : checkTreeNode 11 72 10 [1,8,7,0,2,3,0,0,6,4] [] [] t78828 = true := by
  dsimp only [t78828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117337_ok]
  decide +kernel
def t78827 : CertTree := (.advance 8 10 t117336)
theorem t78827_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,9,6,4] [] [] t78827 = true := by
  dsimp only [t78827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117336_ok]
  decide +kernel
def t78826 : CertTree := (.advance 8 10 t117335)
theorem t78826_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,9,0,6,4] [] [] t78826 = true := by
  dsimp only [t78826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117335_ok]
  decide +kernel
def t78825 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t78825_ok : checkTreeNode 11 72 10 [1,7,0,9,2,3,0,0,6,4] [] [] t78825 = true := by
  decide +kernel
def t78824 : CertTree := (.advance 8 10 t117334)
theorem t78824_ok : checkTreeNode 11 72 10 [1,7,9,0,2,3,0,0,6,4] [] [] t78824 = true := by
  dsimp only [t78824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117334_ok]
  decide +kernel
def t78823 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t78823_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,0,6,4] [9] [] t78823 = true := by
  decide +kernel
def t78822 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78822_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,9,6,7,4] [] [] t78822 = true := by
  decide +kernel
def t78821 : CertTree := (.conflictDup 3 5 8 10)
theorem t78821_ok : checkTreeNode 11 72 10 [1,0,8,9,2,3,0,6,7,4] [] [] t78821 = true := by
  decide +kernel
def t78820 : CertTree := (.conflictDup 1 3 7 10)
theorem t78820_ok : checkTreeNode 11 72 10 [1,9,8,0,2,3,0,6,7,4] [] [] t78820 = true := by
  decide +kernel
def t78819 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78819_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,0,6,7,4] [9] [] t78819 = true := by
  decide +kernel
def t78818 : CertTree := (.branch false t117330 [(2,t117331),(3,t117332),(6,t117333)])
theorem t78818_ok : checkTreeNode 11 72 10 [1,8,0,0,2,3,0,6,7,4] [] [] t78818 = true := by
  dsimp only [t78818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117330_ok,t117331_ok,t117332_ok,t117333_ok]
  decide +kernel
def t78817 : CertTree := (.conflictDup 5 7 8 10)
theorem t78817_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,9,6,8,4] [] [] t78817 = true := by
  decide +kernel
def t78816 : CertTree := (.conflictDup 2 5 7 10)
theorem t78816_ok : checkTreeNode 11 72 10 [1,0,7,9,2,3,0,6,8,4] [] [] t78816 = true := by
  decide +kernel
def t78815 : CertTree := (.advance 0 2 t117329)
theorem t78815_ok : checkTreeNode 11 72 10 [1,9,7,0,2,3,0,6,8,4] [] [] t78815 = true := by
  dsimp only [t78815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117329_ok]
  decide +kernel
def t78814 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78814_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,0,6,8,4] [9] [] t78814 = true := by
  decide +kernel
def t78813 : CertTree := (.branch false t117325 [(3,t117326),(6,t117327),(8,t117328)])
theorem t78813_ok : checkTreeNode 11 72 10 [1,8,7,0,2,3,0,6,0,4] [] [] t78813 = true := by
  dsimp only [t78813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117325_ok,t117326_ok,t117327_ok,t117328_ok]
  decide +kernel
def t78812 : CertTree := (.branch false t117321 [(2,t117322),(3,t117323),(6,t117324)])
theorem t78812_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,6,9,4] [] [] t78812 = true := by
  dsimp only [t78812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117321_ok,t117322_ok,t117323_ok,t117324_ok]
  decide +kernel
def t78811 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t78811_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,9,6,0,4] [] [] t78811 = true := by
  decide +kernel
def t78810 : CertTree := (.branch false t117317 [(2,t117318),(6,t117319),(8,t117320)])
theorem t78810_ok : checkTreeNode 11 72 10 [1,7,0,9,2,3,0,6,0,4] [] [] t78810 = true := by
  dsimp only [t78810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117317_ok,t117318_ok,t117319_ok,t117320_ok]
  decide +kernel
def t78809 : CertTree := (.branch false t117313 [(3,t117314),(6,t117315),(8,t117316)])
theorem t78809_ok : checkTreeNode 11 72 10 [1,7,9,0,2,3,0,6,0,4] [] [] t78809 = true := by
  dsimp only [t78809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117313_ok,t117314_ok,t117315_ok,t117316_ok]
  decide +kernel
def t78808 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t78808_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,6,0,4] [9] [] t78808 = true := by
  decide +kernel
def t78807 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t78807_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,9,8,7,4] [] [] t78807 = true := by
  decide +kernel
def t78806 : CertTree := (.conflictDup 3 5 8 10)
theorem t78806_ok : checkTreeNode 11 72 10 [1,0,6,9,2,3,0,8,7,4] [] [] t78806 = true := by
  decide +kernel
def t78805 : CertTree := (.conflictDup 1 3 7 9)
theorem t78805_ok : checkTreeNode 11 72 10 [1,9,6,0,2,3,0,8,7,4] [] [] t78805 = true := by
  decide +kernel
def t78804 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t78804_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,0,8,7,4] [9] [] t78804 = true := by
  decide +kernel
def t78803 : CertTree := (.branch false t117309 [(3,t117310),(6,t117311),(7,t117312)])
theorem t78803_ok : checkTreeNode 11 72 10 [1,8,6,0,2,3,0,0,7,4] [] [] t78803 = true := by
  dsimp only [t78803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117309_ok,t117310_ok,t117311_ok,t117312_ok]
  decide +kernel
def t78802 : CertTree := (.conflictDup 5 7 8 10)
theorem t78802_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,9,7,8,4] [] [] t78802 = true := by
  decide +kernel
def t78801 : CertTree := (.conflictDup 2 4 7 9)
theorem t78801_ok : checkTreeNode 11 72 10 [1,0,6,9,2,3,0,7,8,4] [] [] t78801 = true := by
  decide +kernel
def t78800 : CertTree := (.conflictDup 1 3 7 9)
theorem t78800_ok : checkTreeNode 11 72 10 [1,9,6,0,2,3,0,7,8,4] [] [] t78800 = true := by
  decide +kernel
def t78799 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78799_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,0,7,8,4] [9] [] t78799 = true := by
  decide +kernel
def t78798 : CertTree := (.branch false t117305 [(3,t117306),(6,t117307),(8,t117308)])
theorem t78798_ok : checkTreeNode 11 72 10 [1,8,6,0,2,3,0,7,0,4] [] [] t78798 = true := by
  dsimp only [t78798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117305_ok,t117306_ok,t117307_ok,t117308_ok]
  decide +kernel
def t78797 : CertTree := (.conflictDup 1 3 8 10)
theorem t78797_ok : checkTreeNode 11 72 10 [1,7,6,0,2,3,0,0,9,4] [] [] t78797 = true := by
  decide +kernel
def t78796 : CertTree := (.branch false t117301 [(3,t117302),(6,t117303),(8,t117304)])
theorem t78796_ok : checkTreeNode 11 72 10 [1,7,6,0,2,3,0,9,0,4] [] [] t78796 = true := by
  dsimp only [t78796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117301_ok,t117302_ok,t117303_ok,t117304_ok]
  decide +kernel
def t78795 : CertTree := (.conflictDup 0 3 4 7)
theorem t78795_ok : checkTreeNode 11 72 10 [1,7,6,0,2,3,9,0,0,4] [] [] t78795 = true := by
  decide +kernel
def t78794 : CertTree := (.conflictDup 0 3 3 6)
theorem t78794_ok : checkTreeNode 11 72 10 [1,7,6,9,2,3,0,0,0,4] [] [] t78794 = true := by
  decide +kernel
def t78793 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t78793_ok : checkTreeNode 11 72 10 [1,7,6,0,2,3,0,0,0,4] [9] [] t78793 = true := by
  decide +kernel
def t78792 : CertTree := (.branch false t117297 [(2,t117298),(3,t117299),(6,t117300)])
theorem t78792_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,9,8,4] [] [] t78792 = true := by
  dsimp only [t78792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117297_ok,t117298_ok,t117299_ok,t117300_ok]
  decide +kernel
def t78791 : CertTree := (.conflictDup 5 7 8 10)
theorem t78791_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,9,0,8,4] [] [] t78791 = true := by
  decide +kernel
def t78790 : CertTree := (.branch false t117293 [(2,t117294),(6,t117295),(7,t117296)])
theorem t78790_ok : checkTreeNode 11 72 10 [1,6,0,9,2,3,0,0,8,4] [] [] t78790 = true := by
  dsimp only [t78790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117293_ok,t117294_ok,t117295_ok,t117296_ok]
  decide +kernel
def t78789 : CertTree := (.branch false t117289 [(3,t117290),(6,t117291),(7,t117292)])
theorem t78789_ok : checkTreeNode 11 72 10 [1,6,9,0,2,3,0,0,8,4] [] [] t78789 = true := by
  dsimp only [t78789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117289_ok,t117290_ok,t117291_ok,t117292_ok]
  decide +kernel
def t78788 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t78788_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,0,8,4] [9] [] t78788 = true := by
  decide +kernel
def t78787 : CertTree := (.branch false t117285 [(2,t117286),(3,t117287),(6,t117288)])
theorem t78787_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,8,9,4] [] [] t78787 = true := by
  dsimp only [t78787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117285_ok,t117286_ok,t117287_ok,t117288_ok]
  decide +kernel
def t78786 : CertTree := (.branch false t117281 [(2,t117282),(3,t117283),(8,t117284)])
theorem t78786_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,9,8,0,4] [] [] t78786 = true := by
  dsimp only [t78786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117281_ok,t117282_ok,t117283_ok,t117284_ok]
  decide +kernel
def t78785 : CertTree := (.branch false t117277 [(2,t117278),(6,t117279),(8,t117280)])
theorem t78785_ok : checkTreeNode 11 72 10 [1,6,0,9,2,3,0,8,0,4] [] [] t78785 = true := by
  dsimp only [t78785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117277_ok,t117278_ok,t117279_ok,t117280_ok]
  decide +kernel
def t78784 : CertTree := (.branch false t117273 [(3,t117274),(6,t117275),(8,t117276)])
theorem t78784_ok : checkTreeNode 11 72 10 [1,6,9,0,2,3,0,8,0,4] [] [] t78784 = true := by
  dsimp only [t78784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117273_ok,t117274_ok,t117275_ok,t117276_ok]
  decide +kernel
def t78783 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t78783_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,8,0,4] [9] [] t78783 = true := by
  decide +kernel
def t78782 : CertTree := (.conflictDup 4 7 8 10)
theorem t78782_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,8,0,9,4] [] [] t78782 = true := by
  decide +kernel
def t78781 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t78781_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,8,9,0,4] [] [] t78781 = true := by
  decide +kernel
def t78780 : CertTree := (.conflictDup 3 5 5 7)
theorem t78780_ok : checkTreeNode 11 72 10 [1,6,0,9,2,3,8,0,0,4] [] [] t78780 = true := by
  decide +kernel
def t78779 : CertTree := (.branch false t117269 [(3,t117270),(7,t117271),(8,t117272)])
theorem t78779_ok : checkTreeNode 11 72 10 [1,6,9,0,2,3,8,0,0,4] [] [] t78779 = true := by
  dsimp only [t78779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117269_ok,t117270_ok,t117271_ok,t117272_ok]
  decide +kernel
def t78778 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78778_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,8,0,0,4] [9] [] t78778 = true := by
  decide +kernel
def t78777 : CertTree := (.branch false t117265 [(3,t117266),(6,t117267),(7,t117268)])
theorem t78777_ok : checkTreeNode 11 72 10 [1,6,8,0,2,3,0,0,9,4] [] [] t78777 = true := by
  dsimp only [t78777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117265_ok,t117266_ok,t117267_ok,t117268_ok]
  decide +kernel
def t78776 : CertTree := (.branch false t117261 [(3,t117262),(6,t117263),(8,t117264)])
theorem t78776_ok : checkTreeNode 11 72 10 [1,6,8,0,2,3,0,9,0,4] [] [] t78776 = true := by
  dsimp only [t78776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117261_ok,t117262_ok,t117263_ok,t117264_ok]
  decide +kernel
def t78775 : CertTree := (.conflictDup 1 3 4 7)
theorem t78775_ok : checkTreeNode 11 72 10 [1,6,8,0,2,3,9,0,0,4] [] [] t78775 = true := by
  decide +kernel
def t78774 : CertTree := (.conflictDup 1 3 3 6)
theorem t78774_ok : checkTreeNode 11 72 10 [1,6,8,9,2,3,0,0,0,4] [] [] t78774 = true := by
  decide +kernel
def t78773 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t78773_ok : checkTreeNode 11 72 10 [1,6,8,0,2,3,0,0,0,4] [9] [] t78773 = true := by
  decide +kernel
def t45384 : CertTree := (.conflictDup 4 7 7 9)
theorem t45384_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,8,7,6,4] [] [] t45384 = true := by
  decide +kernel
def t45383 : CertTree := (.conflictDup 3 5 8 10)
theorem t45383_ok : checkTreeNode 11 72 9 [1,0,0,8,2,3,0,7,6,4] [] [] t45383 = true := by
  decide +kernel
def t45382 : CertTree := (.branch false t78838 [(1,t78839),(3,t78840),(6,t78841)])
theorem t45382_ok : checkTreeNode 11 72 9 [1,0,8,0,2,3,0,7,6,4] [] [] t45382 = true := by
  dsimp only [t45382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78838_ok,t78839_ok,t78840_ok,t78841_ok]
  decide +kernel
def t45381 : CertTree := (.advance 0 2 t78837)
theorem t45381_ok : checkTreeNode 11 72 9 [1,8,0,0,2,3,0,7,6,4] [] [] t45381 = true := by
  dsimp only [t45381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78837_ok]
  decide +kernel
def t45380 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t45380_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,0,7,6,4] [8] [] t45380 = true := by
  decide +kernel
def t45379 : CertTree := (.branch false t78833 [(1,t78834),(3,t78835),(6,t78836)])
theorem t45379_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,8,6,4] [] [] t45379 = true := by
  dsimp only [t45379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78833_ok,t78834_ok,t78835_ok,t78836_ok]
  decide +kernel
def t45378 : CertTree := (.branch false t78829 [(1,t78830),(3,t78831),(7,t78832)])
theorem t45378_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,8,0,6,4] [] [] t45378 = true := by
  dsimp only [t45378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78829_ok,t78830_ok,t78831_ok,t78832_ok]
  decide +kernel
def t45377 : CertTree := (.conflictDup 3 5 8 10)
theorem t45377_ok : checkTreeNode 11 72 9 [1,0,7,8,2,3,0,0,6,4] [] [] t45377 = true := by
  decide +kernel
def t45376 : CertTree := (.advance 0 2 t78828)
theorem t45376_ok : checkTreeNode 11 72 9 [1,8,7,0,2,3,0,0,6,4] [] [] t45376 = true := by
  dsimp only [t45376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78828_ok]
  decide +kernel
def t45375 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t45375_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,0,6,4] [8] [] t45375 = true := by
  decide +kernel
def t45374 : CertTree := (.branch false t78823 [(2,t78824),(3,t78825),(6,t78826),(7,t78827)])
theorem t45374_ok : checkTreeNode 11 72 9 [1,7,0,0,2,3,0,0,6,4] [] [] t45374 = true := by
  dsimp only [t45374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78823_ok,t78824_ok,t78825_ok,t78826_ok,t78827_ok]
  decide +kernel
def t45373 : CertTree := (.conflictDup 5 7 8 10)
theorem t45373_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,8,6,7,4] [] [] t45373 = true := by
  decide +kernel
def t45372 : CertTree := (.conflictDup 3 6 7 9)
theorem t45372_ok : checkTreeNode 11 72 9 [1,0,0,8,2,3,0,6,7,4] [] [] t45372 = true := by
  decide +kernel
def t45371 : CertTree := (.branch false t78819 [(1,t78820),(3,t78821),(6,t78822)])
theorem t45371_ok : checkTreeNode 11 72 9 [1,0,8,0,2,3,0,6,7,4] [] [] t45371 = true := by
  dsimp only [t45371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78819_ok,t78820_ok,t78821_ok,t78822_ok]
  decide +kernel
def t45370 : CertTree := (.advance 0 2 t78818)
theorem t45370_ok : checkTreeNode 11 72 9 [1,8,0,0,2,3,0,6,7,4] [] [] t45370 = true := by
  dsimp only [t45370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78818_ok]
  decide +kernel
def t45369 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45369_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,0,6,7,4] [8] [] t45369 = true := by
  decide +kernel
def t45368 : CertTree := (.branch false t78814 [(1,t78815),(3,t78816),(6,t78817)])
theorem t45368_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,6,8,4] [] [] t45368 = true := by
  dsimp only [t45368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78814_ok,t78815_ok,t78816_ok,t78817_ok]
  decide +kernel
def t45367 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t45367_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,8,6,0,4] [] [] t45367 = true := by
  decide +kernel
def t45366 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t45366_ok : checkTreeNode 11 72 9 [1,0,7,8,2,3,0,6,0,4] [] [] t45366 = true := by
  decide +kernel
def t45365 : CertTree := (.advance 0 2 t78813)
theorem t45365_ok : checkTreeNode 11 72 9 [1,8,7,0,2,3,0,6,0,4] [] [] t45365 = true := by
  dsimp only [t45365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78813_ok]
  decide +kernel
def t45364 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45364_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,6,0,4] [8] [] t45364 = true := by
  decide +kernel
def t45363 : CertTree := (.branch false t78808 [(2,t78809),(3,t78810),(6,t78811),(8,t78812)])
theorem t45363_ok : checkTreeNode 11 72 9 [1,7,0,0,2,3,0,6,0,4] [] [] t45363 = true := by
  dsimp only [t45363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78808_ok,t78809_ok,t78810_ok,t78811_ok,t78812_ok]
  decide +kernel
def t45362 : CertTree := (.branch false t78804 [(1,t78805),(3,t78806),(6,t78807)])
theorem t45362_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,8,7,4] [] [] t45362 = true := by
  dsimp only [t45362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78804_ok,t78805_ok,t78806_ok,t78807_ok]
  decide +kernel
def t45361 : CertTree := (.conflictDup 5 7 8 10)
theorem t45361_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,8,0,7,4] [] [] t45361 = true := by
  decide +kernel
def t45360 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t45360_ok : checkTreeNode 11 72 9 [1,0,6,8,2,3,0,0,7,4] [] [] t45360 = true := by
  decide +kernel
def t45359 : CertTree := (.advance 0 2 t78803)
theorem t45359_ok : checkTreeNode 11 72 9 [1,8,6,0,2,3,0,0,7,4] [] [] t45359 = true := by
  dsimp only [t45359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78803_ok]
  decide +kernel
def t45358 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t45358_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,0,7,4] [8] [] t45358 = true := by
  decide +kernel
def t45357 : CertTree := (.branch false t78799 [(1,t78800),(3,t78801),(6,t78802)])
theorem t45357_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,7,8,4] [] [] t45357 = true := by
  dsimp only [t45357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78799_ok,t78800_ok,t78801_ok,t78802_ok]
  decide +kernel
def t45356 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t45356_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,8,7,0,4] [] [] t45356 = true := by
  decide +kernel
def t45355 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t45355_ok : checkTreeNode 11 72 9 [1,0,6,8,2,3,0,7,0,4] [] [] t45355 = true := by
  decide +kernel
def t45354 : CertTree := (.advance 0 2 t78798)
theorem t45354_ok : checkTreeNode 11 72 9 [1,8,6,0,2,3,0,7,0,4] [] [] t45354 = true := by
  dsimp only [t45354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78798_ok]
  decide +kernel
def t45353 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45353_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,7,0,4] [8] [] t45353 = true := by
  decide +kernel
def t45352 : CertTree := (.branch false t78793 [(3,t78794),(6,t78795),(7,t78796),(8,t78797)])
theorem t45352_ok : checkTreeNode 11 72 9 [1,7,6,0,2,3,0,0,0,4] [] [] t45352 = true := by
  dsimp only [t45352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78793_ok,t78794_ok,t78795_ok,t78796_ok,t78797_ok]
  decide +kernel
def t45351 : CertTree := (.branch false t78788 [(2,t78789),(3,t78790),(6,t78791),(7,t78792)])
theorem t45351_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,0,8,4] [] [] t45351 = true := by
  dsimp only [t45351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78788_ok,t78789_ok,t78790_ok,t78791_ok,t78792_ok]
  decide +kernel
def t45350 : CertTree := (.branch false t78783 [(2,t78784),(3,t78785),(6,t78786),(8,t78787)])
theorem t45350_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,8,0,4] [] [] t45350 = true := by
  dsimp only [t45350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78783_ok,t78784_ok,t78785_ok,t78786_ok,t78787_ok]
  decide +kernel
def t45349 : CertTree := (.branch false t78778 [(2,t78779),(3,t78780),(7,t78781),(8,t78782)])
theorem t45349_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,8,0,0,4] [] [] t45349 = true := by
  dsimp only [t45349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78778_ok,t78779_ok,t78780_ok,t78781_ok,t78782_ok]
  decide +kernel
def t45348 : CertTree := (.dual 10001 [(513,p 0xaaaa94730939441c83c618830c2),(128,p 0xaaa990730839439c834618830c2),(1795,p 0x1544739c18c6),(1154,p 0x264210)] [])
theorem t45348_ok : checkTreeNode 11 72 9 [1,6,0,8,2,3,0,0,0,4] [] [] t45348 = true := by
  decide +kernel
def t45347 : CertTree := (.branch false t78773 [(3,t78774),(6,t78775),(7,t78776),(8,t78777)])
theorem t45347_ok : checkTreeNode 11 72 9 [1,6,8,0,2,3,0,0,0,4] [] [] t45347 = true := by
  dsimp only [t45347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78773_ok,t78774_ok,t78775_ok,t78776_ok,t78777_ok]
  decide +kernel
def t45346 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t45346_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,0,0,4] [8] [] t45346 = true := by
  decide +kernel
def t22375 : CertTree := (.branch false t45380 [(1,t45381),(2,t45382),(3,t45383),(6,t45384)])
theorem t22375_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,7,6,4] [] [] t22375 = true := by
  dsimp only [t22375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45380_ok,t45381_ok,t45382_ok,t45383_ok,t45384_ok]
  decide +kernel
def t22374 : CertTree := (.conflictDup 5 7 8 10)
theorem t22374_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,7,0,6,4] [] [] t22374 = true := by
  decide +kernel
def t22373 : CertTree := (.dual 9998 [(652,p 0x55528e614728839079a3082),(218,p 0x44739c38a1082),(1304,p 0x842038a1082),(217,p 0xa1082)] [])
theorem t22373_ok : checkTreeNode 11 72 8 [1,0,0,7,2,3,0,0,6,4] [] [] t22373 = true := by
  decide +kernel
def t22372 : CertTree := (.branch false t45375 [(1,t45376),(3,t45377),(6,t45378),(7,t45379)])
theorem t22372_ok : checkTreeNode 11 72 8 [1,0,7,0,2,3,0,0,6,4] [] [] t22372 = true := by
  dsimp only [t22372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45375_ok,t45376_ok,t45377_ok,t45378_ok,t45379_ok]
  decide +kernel
def t22371 : CertTree := (.advance 0 2 t45374)
theorem t22371_ok : checkTreeNode 11 72 8 [1,7,0,0,2,3,0,0,6,4] [] [] t22371 = true := by
  dsimp only [t22371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45374_ok]
  decide +kernel
def t22370 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t22370_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,0,6,4] [7] [] t22370 = true := by
  decide +kernel
def t22369 : CertTree := (.branch false t45369 [(1,t45370),(2,t45371),(3,t45372),(6,t45373)])
theorem t22369_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,6,7,4] [] [] t22369 = true := by
  dsimp only [t22369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45369_ok,t45370_ok,t45371_ok,t45372_ok,t45373_ok]
  decide +kernel
def t22368 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t22368_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,7,6,0,4] [] [] t22368 = true := by
  decide +kernel
def t22367 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t22367_ok : checkTreeNode 11 72 8 [1,0,0,7,2,3,0,6,0,4] [] [] t22367 = true := by
  decide +kernel
def t22366 : CertTree := (.branch false t45364 [(1,t45365),(3,t45366),(6,t45367),(8,t45368)])
theorem t22366_ok : checkTreeNode 11 72 8 [1,0,7,0,2,3,0,6,0,4] [] [] t22366 = true := by
  dsimp only [t22366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45364_ok,t45365_ok,t45366_ok,t45367_ok,t45368_ok]
  decide +kernel
def t22365 : CertTree := (.advance 0 2 t45363)
theorem t22365_ok : checkTreeNode 11 72 8 [1,7,0,0,2,3,0,6,0,4] [] [] t22365 = true := by
  dsimp only [t22365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45363_ok]
  decide +kernel
def t22364 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22364_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,6,0,4] [7] [] t22364 = true := by
  decide +kernel
def t22363 : CertTree := (.branch false t45358 [(1,t45359),(3,t45360),(6,t45361),(7,t45362)])
theorem t22363_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,0,7,4] [] [] t22363 = true := by
  dsimp only [t22363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45358_ok,t45359_ok,t45360_ok,t45361_ok,t45362_ok]
  decide +kernel
def t22362 : CertTree := (.branch false t45353 [(1,t45354),(3,t45355),(6,t45356),(8,t45357)])
theorem t22362_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,7,0,4] [] [] t22362 = true := by
  dsimp only [t22362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45353_ok,t45354_ok,t45355_ok,t45356_ok,t45357_ok]
  decide +kernel
def t22361 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c831a3082),(1429,p 0x1521080a1082)] [])
theorem t22361_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,7,0,0,4] [] [] t22361 = true := by
  decide +kernel
def t22360 : CertTree := (.dual 10000 [(714,p 0xaaaa94730a39439c81ce31a3082),(715,p 0x1525080e1882)] [])
theorem t22360_ok : checkTreeNode 11 72 8 [1,0,6,7,2,3,0,0,0,4] [] [] t22360 = true := by
  decide +kernel
def t22359 : CertTree := (.advance 0 2 t45352)
theorem t22359_ok : checkTreeNode 11 72 8 [1,7,6,0,2,3,0,0,0,4] [] [] t22359 = true := by
  dsimp only [t22359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45352_ok]
  decide +kernel
def t22358 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22358_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,0,0,4] [7] [] t22358 = true := by
  decide +kernel
def t22357 : CertTree := (.branch false t45346 [(2,t45347),(3,t45348),(6,t45349),(7,t45350),(8,t45351)])
theorem t22357_ok : checkTreeNode 11 72 8 [1,6,0,0,2,3,0,0,0,4] [] [] t22357 = true := by
  dsimp only [t22357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45346_ok,t45347_ok,t45348_ok,t45349_ok,t45350_ok,t45351_ok]
  decide +kernel
def t8530 : CertTree := (.branch false t22370 [(1,t22371),(2,t22372),(3,t22373),(6,t22374),(7,t22375)])
theorem t8530_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,0,6,4] [] [] t8530 = true := by
  dsimp only [t8530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22370_ok,t22371_ok,t22372_ok,t22373_ok,t22374_ok,t22375_ok]
  decide +kernel
def t8529 : CertTree := (.branch false t22364 [(1,t22365),(2,t22366),(3,t22367),(6,t22368),(8,t22369)])
theorem t8529_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,6,0,4] [] [] t8529 = true := by
  dsimp only [t8529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22364_ok,t22365_ok,t22366_ok,t22367_ok,t22368_ok,t22369_ok]
  decide +kernel
def t8528 : CertTree := (.dual 9996 [(581,p 0x1554a41c520c29052279a3082),(407,p 0x1554841c420c21051a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8528_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,6,0,0,4] [] [] t8528 = true := by
  decide +kernel
def t8527 : CertTree := (.dual 10001 [(171,p 0x1555528e614728a39079a3082),(641,p 0x1555524e610728839069a3082),(43,p 0x1554739c48a1082),(897,p 0x1521080a1082)] [])
theorem t8527_ok : checkTreeNode 11 72 7 [1,0,0,6,2,3,0,0,0,4] [] [] t8527 = true := by
  decide +kernel
def t8526 : CertTree := (.branch false t22358 [(1,t22359),(3,t22360),(6,t22361),(7,t22362),(8,t22363)])
theorem t8526_ok : checkTreeNode 11 72 7 [1,0,6,0,2,3,0,0,0,4] [] [] t8526 = true := by
  dsimp only [t8526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22358_ok,t22359_ok,t22360_ok,t22361_ok,t22362_ok,t22363_ok]
  decide +kernel
def t8525 : CertTree := (.advance 0 2 t22357)
theorem t8525_ok : checkTreeNode 11 72 7 [1,6,0,0,2,3,0,0,0,4] [] [] t8525 = true := by
  dsimp only [t8525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22357_ok]
  decide +kernel
def t8524 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t8524_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,0,0,4] [6] [] t8524 = true := by
  decide +kernel
def t2518 : CertTree := (.branch false t8524 [(1,t8525),(2,t8526),(3,t8527),(6,t8528),(7,t8529),(8,t8530)])
theorem t2518_ok : checkTreeNode 11 72 6 [1,0,0,0,2,3,0,0,0,4] [] [] t2518 = true := by
  dsimp only [t2518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8524_ok,t8525_ok,t8526_ok,t8527_ok,t8528_ok,t8529_ok,t8530_ok]
  decide +kernel
def t529 : CertTree := (.advance 4 6 t2518)
theorem t529_ok : checkTreeNode 11 72 5 [1,0,0,0,2,3,0,0,0,4] [] [] t529 = true := by
  dsimp only [t529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2518_ok]
  decide +kernel
end Pure11L72
