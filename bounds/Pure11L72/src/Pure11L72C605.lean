import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230545 : CertTree := (.conflictDup 2 4 7 10)
theorem t230545_ok : checkTreeNode 11 72 19 [3,4,5,18,1,10,6,8,13,2] [] [] t230545 = true := by
  decide +kernel
def t230544 : CertTree := (.dual 11 [(1,p 0x78c41852082902)] [])
theorem t230544_ok : checkTreeNode 11 72 19 [3,4,5,0,1,10,6,8,13,2] [18] [] t230544 = true := by
  decide +kernel
def t230305 : CertTree := (.branch false t230544 [(3,t230545)])
theorem t230305_ok : checkTreeNode 11 72 18 [3,4,5,0,1,10,6,8,13,2] [] [] t230305 = true := by
  dsimp only [t230305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230544_ok,t230545_ok]
  decide +kernel
def t229791 : CertTree := (.advance 4 7 t230305)
theorem t229791_ok : checkTreeNode 11 72 17 [3,4,5,0,1,10,6,8,13,2] [] [] t229791 = true := by
  dsimp only [t229791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230305_ok]
  decide +kernel
def t228393 : CertTree := (.conflictDup 3 5 7 9)
theorem t228393_ok : checkTreeNode 11 72 16 [3,4,5,15,1,13,11,10,6,2] [] [] t228393 = true := by
  decide +kernel
def t228392 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228392_ok : checkTreeNode 11 72 16 [3,4,5,0,1,13,11,10,6,2] [15] [] t228392 = true := by
  decide +kernel
def t228391 : CertTree := (.conflictDup 3 6 6 10)
theorem t228391_ok : checkTreeNode 11 72 16 [3,4,5,15,1,13,10,11,6,2] [] [] t228391 = true := by
  decide +kernel
def t228390 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228390_ok : checkTreeNode 11 72 16 [3,4,5,0,1,13,10,11,6,2] [15] [] t228390 = true := by
  decide +kernel
def t228389 : CertTree := (.advance 5 7 t229791)
theorem t228389_ok : checkTreeNode 11 72 16 [3,4,5,0,1,10,6,8,13,2] [] [] t228389 = true := by
  dsimp only [t228389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229791_ok]
  decide +kernel
def t225612 : CertTree := (.conflictDup 2 4 7 10)
theorem t225612_ok : checkTreeNode 11 72 15 [3,4,14,5,1,12,11,9,8,2] [] [] t225612 = true := by
  decide +kernel
def t225611 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225611_ok : checkTreeNode 11 72 15 [3,4,0,5,1,12,11,9,8,2] [14] [] t225611 = true := by
  decide +kernel
def t225610 : CertTree := (.branch false t228392 [(3,t228393)])
theorem t225610_ok : checkTreeNode 11 72 15 [3,4,5,0,1,13,11,10,6,2] [] [] t225610 = true := by
  dsimp only [t225610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228392_ok,t228393_ok]
  decide +kernel
def t225609 : CertTree := (.branch false t228390 [(3,t228391)])
theorem t225609_ok : checkTreeNode 11 72 15 [3,4,5,0,1,13,10,11,6,2] [] [] t225609 = true := by
  dsimp only [t225609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228390_ok,t228391_ok]
  decide +kernel
def t225608 : CertTree := (.advance 8 10 t228389)
theorem t225608_ok : checkTreeNode 11 72 15 [3,4,5,0,1,10,6,8,13,2] [] [] t225608 = true := by
  dsimp only [t225608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228389_ok]
  decide +kernel
def t219921 : CertTree := (.branch false t225611 [(2,t225612)])
theorem t219921_ok : checkTreeNode 11 72 14 [3,4,0,5,1,12,11,9,8,2] [] [] t219921 = true := by
  dsimp only [t219921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225611_ok,t225612_ok]
  decide +kernel
def t219920 : CertTree := (.conflictDup 4 7 7 9)
theorem t219920_ok : checkTreeNode 11 72 14 [3,4,0,5,1,11,9,13,8,2] [] [] t219920 = true := by
  decide +kernel
def t219919 : CertTree := (.conflictDup 0 3 5 7)
theorem t219919_ok : checkTreeNode 11 72 14 [3,4,13,5,1,11,9,0,8,2] [] [] t219919 = true := by
  decide +kernel
def t219918 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219918_ok : checkTreeNode 11 72 14 [3,4,0,5,1,11,9,0,8,2] [13] [] t219918 = true := by
  decide +kernel
def t219917 : CertTree := (.conflictDup 1 5 7 10)
theorem t219917_ok : checkTreeNode 11 72 14 [3,4,13,5,1,10,8,9,12,2] [] [] t219917 = true := by
  decide +kernel
def t219916 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t219916_ok : checkTreeNode 11 72 14 [3,4,0,5,1,10,8,9,12,2] [13] [] t219916 = true := by
  decide +kernel
def t219915 : CertTree := (.advance 4 6 t225610)
theorem t219915_ok : checkTreeNode 11 72 14 [3,4,5,0,1,13,11,10,6,2] [] [] t219915 = true := by
  dsimp only [t219915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225610_ok]
  decide +kernel
def t219914 : CertTree := (.conflictDup 2 4 7 10)
theorem t219914_ok : checkTreeNode 11 72 14 [3,4,5,13,1,0,11,10,6,2] [] [] t219914 = true := by
  decide +kernel
def t219913 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219913_ok : checkTreeNode 11 72 14 [3,4,5,0,1,0,11,10,6,2] [13] [] t219913 = true := by
  decide +kernel
def t219912 : CertTree := (.advance 4 6 t225609)
theorem t219912_ok : checkTreeNode 11 72 14 [3,4,5,0,1,13,10,11,6,2] [] [] t219912 = true := by
  dsimp only [t219912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225609_ok]
  decide +kernel
def t219911 : CertTree := (.conflictDup 2 5 7 10)
theorem t219911_ok : checkTreeNode 11 72 14 [3,4,5,13,1,0,10,11,6,2] [] [] t219911 = true := by
  decide +kernel
def t219910 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219910_ok : checkTreeNode 11 72 14 [3,4,5,0,1,0,10,11,6,2] [13] [] t219910 = true := by
  decide +kernel
def t219909 : CertTree := (.conflictDup 4 7 7 9)
theorem t219909_ok : checkTreeNode 11 72 14 [3,4,5,0,1,10,8,6,13,2] [] [] t219909 = true := by
  decide +kernel
def t219908 : CertTree := (.conflictDup 3 5 6 8)
theorem t219908_ok : checkTreeNode 11 72 14 [3,4,5,13,1,10,8,6,0,2] [] [] t219908 = true := by
  decide +kernel
def t219907 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219907_ok : checkTreeNode 11 72 14 [3,4,5,0,1,10,8,6,0,2] [13] [] t219907 = true := by
  decide +kernel
def t219906 : CertTree := (.conflictDup 5 7 7 9)
theorem t219906_ok : checkTreeNode 11 72 14 [3,4,5,0,1,13,6,11,8,2] [] [] t219906 = true := by
  decide +kernel
def t219905 : CertTree := (.conflictDup 2 5 7 9)
theorem t219905_ok : checkTreeNode 11 72 14 [3,4,5,13,1,0,6,11,8,2] [] [] t219905 = true := by
  decide +kernel
def t219904 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219904_ok : checkTreeNode 11 72 14 [3,4,5,0,1,0,6,11,8,2] [13] [] t219904 = true := by
  decide +kernel
def t219903 : CertTree := (.advance 6 8 t225608)
theorem t219903_ok : checkTreeNode 11 72 14 [3,4,5,0,1,10,6,8,13,2] [] [] t219903 = true := by
  dsimp only [t219903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225608_ok]
  decide +kernel
def t219902 : CertTree := (.conflictDup 3 5 6 8)
theorem t219902_ok : checkTreeNode 11 72 14 [3,4,5,13,1,10,6,8,0,2] [] [] t219902 = true := by
  decide +kernel
def t219901 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219901_ok : checkTreeNode 11 72 14 [3,4,5,0,1,10,6,8,0,2] [13] [] t219901 = true := by
  decide +kernel
def t206964 : CertTree := (.advance 4 6 t219921)
theorem t206964_ok : checkTreeNode 11 72 13 [3,4,0,5,1,12,11,9,8,2] [] [] t206964 = true := by
  dsimp only [t206964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219921_ok]
  decide +kernel
def t206963 : CertTree := (.conflictDup 0 3 7 10)
theorem t206963_ok : checkTreeNode 11 72 13 [3,4,12,5,1,0,11,9,8,2] [] [] t206963 = true := by
  decide +kernel
def t206962 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206962_ok : checkTreeNode 11 72 13 [3,4,0,5,1,0,11,9,8,2] [12] [] t206962 = true := by
  decide +kernel
def t206961 : CertTree := (.conflictDup 5 7 7 10)
theorem t206961_ok : checkTreeNode 11 72 13 [3,4,0,5,1,12,9,11,8,2] [] [] t206961 = true := by
  decide +kernel
def t206960 : CertTree := (.conflictDup 1 4 7 10)
theorem t206960_ok : checkTreeNode 11 72 13 [3,4,12,5,1,0,9,11,8,2] [] [] t206960 = true := by
  decide +kernel
def t206959 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206959_ok : checkTreeNode 11 72 13 [3,4,0,5,1,0,9,11,8,2] [12] [] t206959 = true := by
  decide +kernel
def t206958 : CertTree := (.branch false t219918 [(2,t219919),(7,t219920)])
theorem t206958_ok : checkTreeNode 11 72 13 [3,4,0,5,1,11,9,0,8,2] [] [] t206958 = true := by
  dsimp only [t206958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219918_ok,t219919_ok,t219920_ok]
  decide +kernel
def t206957 : CertTree := (.conflictDup 3 6 6 8)
theorem t206957_ok : checkTreeNode 11 72 13 [3,4,0,5,1,12,10,8,9,2] [] [] t206957 = true := by
  decide +kernel
def t206956 : CertTree := (.conflictDup 0 3 7 10)
theorem t206956_ok : checkTreeNode 11 72 13 [3,4,12,5,1,0,10,8,9,2] [] [] t206956 = true := by
  decide +kernel
def t206955 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206955_ok : checkTreeNode 11 72 13 [3,4,0,5,1,0,10,8,9,2] [12] [] t206955 = true := by
  decide +kernel
def t206954 : CertTree := (.conflictDup 4 7 7 9)
theorem t206954_ok : checkTreeNode 11 72 13 [3,4,0,5,1,10,9,8,12,2] [] [] t206954 = true := by
  decide +kernel
def t206953 : CertTree := (.conflictDup 2 4 6 8)
theorem t206953_ok : checkTreeNode 11 72 13 [3,4,12,5,1,10,9,8,0,2] [] [] t206953 = true := by
  decide +kernel
def t206952 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206952_ok : checkTreeNode 11 72 13 [3,4,0,5,1,10,9,8,0,2] [12] [] t206952 = true := by
  decide +kernel
def t206951 : CertTree := (.conflictDup 5 7 7 10)
theorem t206951_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,12,8,11,2] [] [] t206951 = true := by
  decide +kernel
def t206950 : CertTree := (.conflictDup 1 4 7 10)
theorem t206950_ok : checkTreeNode 11 72 13 [3,4,12,5,1,9,0,8,11,2] [] [] t206950 = true := by
  decide +kernel
def t206949 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t206949_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,0,8,11,2] [12] [] t206949 = true := by
  decide +kernel
def t206948 : CertTree := (.conflictDup 5 7 7 9)
theorem t206948_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,11,8,12,2] [] [] t206948 = true := by
  decide +kernel
def t206947 : CertTree := (.conflictDup 0 3 6 8)
theorem t206947_ok : checkTreeNode 11 72 13 [3,4,12,5,1,9,11,8,0,2] [] [] t206947 = true := by
  decide +kernel
def t206946 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206946_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,11,8,0,2] [12] [] t206946 = true := by
  decide +kernel
def t206945 : CertTree := (.conflictDup 4 7 7 10)
theorem t206945_ok : checkTreeNode 11 72 13 [3,4,0,5,1,12,8,10,9,2] [] [] t206945 = true := by
  decide +kernel
def t206944 : CertTree := (.conflictDup 1 4 7 10)
theorem t206944_ok : checkTreeNode 11 72 13 [3,4,12,5,1,0,8,10,9,2] [] [] t206944 = true := by
  decide +kernel
def t206943 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206943_ok : checkTreeNode 11 72 13 [3,4,0,5,1,0,8,10,9,2] [12] [] t206943 = true := by
  decide +kernel
def t206942 : CertTree := (.branch false t219916 [(2,t219917)])
theorem t206942_ok : checkTreeNode 11 72 13 [3,4,0,5,1,10,8,9,12,2] [] [] t206942 = true := by
  dsimp only [t206942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219916_ok,t219917_ok]
  decide +kernel
def t206941 : CertTree := (.conflictDup 2 4 6 8)
theorem t206941_ok : checkTreeNode 11 72 13 [3,4,12,5,1,10,8,9,0,2] [] [] t206941 = true := by
  decide +kernel
def t206940 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206940_ok : checkTreeNode 11 72 13 [3,4,0,5,1,10,8,9,0,2] [12] [] t206940 = true := by
  decide +kernel
def t206939 : CertTree := (.conflictDup 3 7 7 9)
theorem t206939_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,8,12,11,2] [] [] t206939 = true := by
  decide +kernel
def t206938 : CertTree := (.conflictDup 2 4 5 7)
theorem t206938_ok : checkTreeNode 11 72 13 [3,4,12,5,1,9,8,0,11,2] [] [] t206938 = true := by
  decide +kernel
def t206937 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206937_ok : checkTreeNode 11 72 13 [3,4,0,5,1,9,8,0,11,2] [12] [] t206937 = true := by
  decide +kernel
def t206936 : CertTree := (.branch false t219913 [(3,t219914),(5,t219915)])
theorem t206936_ok : checkTreeNode 11 72 13 [3,4,5,0,1,0,11,10,6,2] [] [] t206936 = true := by
  dsimp only [t206936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219913_ok,t219914_ok,t219915_ok]
  decide +kernel
def t206935 : CertTree := (.branch false t219910 [(3,t219911),(5,t219912)])
theorem t206935_ok : checkTreeNode 11 72 13 [3,4,5,0,1,0,10,11,6,2] [] [] t206935 = true := by
  dsimp only [t206935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219910_ok,t219911_ok,t219912_ok]
  decide +kernel
def t206934 : CertTree := (.branch false t219907 [(3,t219908),(8,t219909)])
theorem t206934_ok : checkTreeNode 11 72 13 [3,4,5,0,1,10,8,6,0,2] [] [] t206934 = true := by
  dsimp only [t206934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219907_ok,t219908_ok,t219909_ok]
  decide +kernel
def t206933 : CertTree := (.branch false t219904 [(3,t219905),(5,t219906)])
theorem t206933_ok : checkTreeNode 11 72 13 [3,4,5,0,1,0,6,11,8,2] [] [] t206933 = true := by
  dsimp only [t206933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219904_ok,t219905_ok,t219906_ok]
  decide +kernel
def t206932 : CertTree := (.branch false t219901 [(3,t219902),(8,t219903)])
theorem t206932_ok : checkTreeNode 11 72 13 [3,4,5,0,1,10,6,8,0,2] [] [] t206932 = true := by
  dsimp only [t206932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219901_ok,t219902_ok,t219903_ok]
  decide +kernel
def t182396 : CertTree := (.branch false t206962 [(2,t206963),(5,t206964)])
theorem t182396_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,11,9,8,2] [] [] t182396 = true := by
  dsimp only [t182396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206962_ok,t206963_ok,t206964_ok]
  decide +kernel
def t182395 : CertTree := (.conflictDup 3 6 7 9)
theorem t182395_ok : checkTreeNode 11 72 12 [3,4,0,5,1,11,0,9,8,2] [] [] t182395 = true := by
  decide +kernel
def t182394 : CertTree := (.conflictDup 2 5 7 9)
theorem t182394_ok : checkTreeNode 11 72 12 [3,4,11,5,1,0,0,9,8,2] [] [] t182394 = true := by
  decide +kernel
def t182393 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t182393_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,0,9,8,2] [11] [] t182393 = true := by
  decide +kernel
def t182392 : CertTree := (.branch false t206959 [(2,t206960),(5,t206961)])
theorem t182392_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,9,11,8,2] [] [] t182392 = true := by
  dsimp only [t182392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206959_ok,t206960_ok,t206961_ok]
  decide +kernel
def t182391 : CertTree := (.advance 4 6 t206958)
theorem t182391_ok : checkTreeNode 11 72 12 [3,4,0,5,1,11,9,0,8,2] [] [] t182391 = true := by
  dsimp only [t182391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206958_ok]
  decide +kernel
def t182390 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182390_ok : checkTreeNode 11 72 12 [3,4,11,5,1,0,9,0,8,2] [] [] t182390 = true := by
  decide +kernel
def t182389 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182389_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,9,0,8,2] [11] [] t182389 = true := by
  decide +kernel
def t182388 : CertTree := (.branch false t206955 [(2,t206956),(5,t206957)])
theorem t182388_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,10,8,9,2] [] [] t182388 = true := by
  dsimp only [t182388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206955_ok,t206956_ok,t206957_ok]
  decide +kernel
def t182387 : CertTree := (.conflictDup 4 6 8 10)
theorem t182387_ok : checkTreeNode 11 72 12 [3,4,0,5,1,11,9,8,10,2] [] [] t182387 = true := by
  decide +kernel
def t182386 : CertTree := (.conflictDup 1 4 7 10)
theorem t182386_ok : checkTreeNode 11 72 12 [3,4,11,5,1,0,9,8,10,2] [] [] t182386 = true := by
  decide +kernel
def t182385 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182385_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,9,8,10,2] [11] [] t182385 = true := by
  decide +kernel
def t182384 : CertTree := (.branch false t206952 [(2,t206953),(8,t206954)])
theorem t182384_ok : checkTreeNode 11 72 12 [3,4,0,5,1,10,9,8,0,2] [] [] t182384 = true := by
  dsimp only [t182384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206952_ok,t206953_ok,t206954_ok]
  decide +kernel
def t182383 : CertTree := (.branch false t206949 [(2,t206950),(6,t206951)])
theorem t182383_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,0,8,11,2] [] [] t182383 = true := by
  dsimp only [t182383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206949_ok,t206950_ok,t206951_ok]
  decide +kernel
def t182382 : CertTree := (.branch false t206946 [(2,t206947),(8,t206948)])
theorem t182382_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,11,8,0,2] [] [] t182382 = true := by
  dsimp only [t182382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206946_ok,t206947_ok,t206948_ok]
  decide +kernel
def t182381 : CertTree := (.conflictDup 1 3 3 6)
theorem t182381_ok : checkTreeNode 11 72 12 [3,4,11,5,1,9,0,8,0,2] [] [] t182381 = true := by
  decide +kernel
def t182380 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t182380_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,0,8,0,2] [11] [] t182380 = true := by
  decide +kernel
def t182379 : CertTree := (.branch false t206943 [(2,t206944),(5,t206945)])
theorem t182379_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,8,10,9,2] [] [] t182379 = true := by
  dsimp only [t182379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206943_ok,t206944_ok,t206945_ok]
  decide +kernel
def t182378 : CertTree := (.conflictDup 4 6 8 10)
theorem t182378_ok : checkTreeNode 11 72 12 [3,4,0,5,1,11,8,9,10,2] [] [] t182378 = true := by
  decide +kernel
def t182377 : CertTree := (.conflictDup 1 5 7 10)
theorem t182377_ok : checkTreeNode 11 72 12 [3,4,11,5,1,0,8,9,10,2] [] [] t182377 = true := by
  decide +kernel
def t182376 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182376_ok : checkTreeNode 11 72 12 [3,4,0,5,1,0,8,9,10,2] [11] [] t182376 = true := by
  decide +kernel
def t182375 : CertTree := (.branch false t206940 [(2,t206941),(8,t206942)])
theorem t182375_ok : checkTreeNode 11 72 12 [3,4,0,5,1,10,8,9,0,2] [] [] t182375 = true := by
  dsimp only [t182375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206940_ok,t206941_ok,t206942_ok]
  decide +kernel
def t182374 : CertTree := (.branch false t206937 [(2,t206938),(7,t206939)])
theorem t182374_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,8,0,11,2] [] [] t182374 = true := by
  dsimp only [t182374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206937_ok,t206938_ok,t206939_ok]
  decide +kernel
def t182373 : CertTree := (.dual 11 [(1,p 0x54a4a0524e34618828c2)] [])
theorem t182373_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,8,11,0,2] [] [] t182373 = true := by
  decide +kernel
def t182372 : CertTree := (.conflictDup 2 5 5 7)
theorem t182372_ok : checkTreeNode 11 72 12 [3,4,11,5,1,9,8,0,0,2] [] [] t182372 = true := by
  decide +kernel
def t182371 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t182371_ok : checkTreeNode 11 72 12 [3,4,0,5,1,9,8,0,0,2] [11] [] t182371 = true := by
  decide +kernel
def t182370 : CertTree := (.advance 0 3 t206936)
theorem t182370_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,11,10,6,2] [] [] t182370 = true := by
  dsimp only [t182370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206936_ok]
  decide +kernel
def t182369 : CertTree := (.conflictDup 0 3 4 6)
theorem t182369_ok : checkTreeNode 11 72 12 [3,4,5,0,1,11,0,10,6,2] [] [] t182369 = true := by
  decide +kernel
def t182368 : CertTree := (.conflictDup 2 4 7 9)
theorem t182368_ok : checkTreeNode 11 72 12 [3,4,5,11,1,0,0,10,6,2] [] [] t182368 = true := by
  decide +kernel
def t182367 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t182367_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,0,10,6,2] [11] [] t182367 = true := by
  decide +kernel
def t182366 : CertTree := (.advance 0 3 t206935)
theorem t182366_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,10,11,6,2] [] [] t182366 = true := by
  dsimp only [t182366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206935_ok]
  decide +kernel
def t182365 : CertTree := (.conflictDup 0 3 4 6)
theorem t182365_ok : checkTreeNode 11 72 12 [3,4,5,0,1,11,10,0,6,2] [] [] t182365 = true := by
  decide +kernel
def t182364 : CertTree := (.conflictDup 0 3 3 5)
theorem t182364_ok : checkTreeNode 11 72 12 [3,4,5,11,1,0,10,0,6,2] [] [] t182364 = true := by
  decide +kernel
def t182363 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t182363_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,10,0,6,2] [11] [] t182363 = true := by
  decide +kernel
def t182362 : CertTree := (.advance 0 3 t206934)
theorem t182362_ok : checkTreeNode 11 72 12 [3,4,5,0,1,10,8,6,0,2] [] [] t182362 = true := by
  dsimp only [t182362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206934_ok]
  decide +kernel
def t182361 : CertTree := (.advance 0 3 t206933)
theorem t182361_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,6,11,8,2] [] [] t182361 = true := by
  dsimp only [t182361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206933_ok]
  decide +kernel
def t182360 : CertTree := (.conflictDup 0 3 4 6)
theorem t182360_ok : checkTreeNode 11 72 12 [3,4,5,0,1,11,6,0,8,2] [] [] t182360 = true := by
  decide +kernel
def t182359 : CertTree := (.conflictDup 0 3 3 5)
theorem t182359_ok : checkTreeNode 11 72 12 [3,4,5,11,1,0,6,0,8,2] [] [] t182359 = true := by
  decide +kernel
def t182358 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t182358_ok : checkTreeNode 11 72 12 [3,4,5,0,1,0,6,0,8,2] [11] [] t182358 = true := by
  decide +kernel
def t182357 : CertTree := (.advance 0 3 t206932)
theorem t182357_ok : checkTreeNode 11 72 12 [3,4,5,0,1,10,6,8,0,2] [] [] t182357 = true := by
  dsimp only [t182357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206932_ok]
  decide +kernel
def t149286 : CertTree := (.branch false t182393 [(2,t182394),(5,t182395),(6,t182396)])
theorem t149286_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,0,9,8,2] [] [] t149286 = true := by
  dsimp only [t149286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182393_ok,t182394_ok,t182395_ok,t182396_ok]
  decide +kernel
def t149285 : CertTree := (.branch false t182389 [(2,t182390),(5,t182391),(7,t182392)])
theorem t149285_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,9,0,8,2] [] [] t149285 = true := by
  dsimp only [t149285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182389_ok,t182390_ok,t182391_ok,t182392_ok]
  decide +kernel
def t149284 : CertTree := (.advance 8 10 t182388)
theorem t149284_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,10,8,9,2] [] [] t149284 = true := by
  dsimp only [t149284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182388_ok]
  decide +kernel
def t149283 : CertTree := (.conflictDup 4 6 8 10)
theorem t149283_ok : checkTreeNode 11 72 11 [3,4,0,5,1,10,0,8,9,2] [] [] t149283 = true := by
  decide +kernel
def t149282 : CertTree := (.conflictDup 1 4 7 10)
theorem t149282_ok : checkTreeNode 11 72 11 [3,4,10,5,1,0,0,8,9,2] [] [] t149282 = true := by
  decide +kernel
def t149281 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t149281_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,0,8,9,2] [10] [] t149281 = true := by
  decide +kernel
def t149280 : CertTree := (.branch false t182385 [(2,t182386),(5,t182387)])
theorem t149280_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,9,8,10,2] [] [] t149280 = true := by
  dsimp only [t149280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182385_ok,t182386_ok,t182387_ok]
  decide +kernel
def t149279 : CertTree := (.advance 4 6 t182384)
theorem t149279_ok : checkTreeNode 11 72 11 [3,4,0,5,1,10,9,8,0,2] [] [] t149279 = true := by
  dsimp only [t149279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182384_ok]
  decide +kernel
def t149278 : CertTree := (.conflictDup 0 3 6 8)
theorem t149278_ok : checkTreeNode 11 72 11 [3,4,10,5,1,0,9,8,0,2] [] [] t149278 = true := by
  decide +kernel
def t149277 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t149277_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,9,8,0,2] [10] [] t149277 = true := by
  decide +kernel
def t149276 : CertTree := (.branch false t182380 [(2,t182381),(6,t182382),(8,t182383)])
theorem t149276_ok : checkTreeNode 11 72 11 [3,4,0,5,1,9,0,8,0,2] [] [] t149276 = true := by
  dsimp only [t149276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182380_ok,t182381_ok,t182382_ok,t182383_ok]
  decide +kernel
def t149275 : CertTree := (.advance 8 10 t182379)
theorem t149275_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,8,10,9,2] [] [] t149275 = true := by
  dsimp only [t149275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182379_ok]
  decide +kernel
def t149274 : CertTree := (.conflictDup 4 6 8 10)
theorem t149274_ok : checkTreeNode 11 72 11 [3,4,0,5,1,10,8,0,9,2] [] [] t149274 = true := by
  decide +kernel
def t149273 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149273_ok : checkTreeNode 11 72 11 [3,4,10,5,1,0,8,0,9,2] [] [] t149273 = true := by
  decide +kernel
def t149272 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149272_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,8,0,9,2] [10] [] t149272 = true := by
  decide +kernel
def t149271 : CertTree := (.branch false t182376 [(2,t182377),(5,t182378)])
theorem t149271_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,8,9,10,2] [] [] t149271 = true := by
  dsimp only [t149271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182376_ok,t182377_ok,t182378_ok]
  decide +kernel
def t149270 : CertTree := (.advance 4 6 t182375)
theorem t149270_ok : checkTreeNode 11 72 11 [3,4,0,5,1,10,8,9,0,2] [] [] t149270 = true := by
  dsimp only [t149270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182375_ok]
  decide +kernel
def t149269 : CertTree := (.conflictDup 0 3 6 8)
theorem t149269_ok : checkTreeNode 11 72 11 [3,4,10,5,1,0,8,9,0,2] [] [] t149269 = true := by
  decide +kernel
def t149268 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t149268_ok : checkTreeNode 11 72 11 [3,4,0,5,1,0,8,9,0,2] [10] [] t149268 = true := by
  decide +kernel
def t149267 : CertTree := (.branch false t182371 [(2,t182372),(7,t182373),(8,t182374)])
theorem t149267_ok : checkTreeNode 11 72 11 [3,4,0,5,1,9,8,0,0,2] [] [] t149267 = true := by
  dsimp only [t149267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182371_ok,t182372_ok,t182373_ok,t182374_ok]
  decide +kernel
def t149266 : CertTree := (.branch false t182367 [(3,t182368),(5,t182369),(6,t182370)])
theorem t149266_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,0,10,6,2] [] [] t149266 = true := by
  dsimp only [t149266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182367_ok,t182368_ok,t182369_ok,t182370_ok]
  decide +kernel
def t149265 : CertTree := (.branch false t182363 [(3,t182364),(5,t182365),(7,t182366)])
theorem t149265_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,10,0,6,2] [] [] t149265 = true := by
  dsimp only [t149265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182363_ok,t182364_ok,t182365_ok,t182366_ok]
  decide +kernel
def t149264 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t149264_ok : checkTreeNode 11 72 11 [3,4,5,0,1,10,0,0,6,2] [] [] t149264 = true := by
  decide +kernel
def t149263 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t149263_ok : checkTreeNode 11 72 11 [3,4,5,10,1,0,0,0,6,2] [] [] t149263 = true := by
  decide +kernel
def t149262 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t149262_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,0,0,6,2] [10] [] t149262 = true := by
  decide +kernel
def t149261 : CertTree := (.conflictDup 0 3 8 10)
theorem t149261_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,8,6,10,2] [] [] t149261 = true := by
  decide +kernel
def t149260 : CertTree := (.advance 4 6 t182362)
theorem t149260_ok : checkTreeNode 11 72 11 [3,4,5,0,1,10,8,6,0,2] [] [] t149260 = true := by
  dsimp only [t149260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182362_ok]
  decide +kernel
def t149259 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t149259_ok : checkTreeNode 11 72 11 [3,4,5,10,1,0,8,6,0,2] [] [] t149259 = true := by
  decide +kernel
def t149258 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149258_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,8,6,0,2] [10] [] t149258 = true := by
  decide +kernel
def t149257 : CertTree := (.branch false t182358 [(3,t182359),(5,t182360),(7,t182361)])
theorem t149257_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,6,0,8,2] [] [] t149257 = true := by
  dsimp only [t149257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182358_ok,t182359_ok,t182360_ok,t182361_ok]
  decide +kernel
def t149256 : CertTree := (.conflictDup 0 3 8 10)
theorem t149256_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,6,8,10,2] [] [] t149256 = true := by
  decide +kernel
def t149255 : CertTree := (.advance 4 6 t182357)
theorem t149255_ok : checkTreeNode 11 72 11 [3,4,5,0,1,10,6,8,0,2] [] [] t149255 = true := by
  dsimp only [t149255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182357_ok]
  decide +kernel
def t149254 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t149254_ok : checkTreeNode 11 72 11 [3,4,5,10,1,0,6,8,0,2] [] [] t149254 = true := by
  decide +kernel
def t149253 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149253_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,6,8,0,2] [10] [] t149253 = true := by
  decide +kernel
def t110114 : CertTree := (.advance 8 10 t149286)
theorem t110114_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,0,9,8,2] [] [] t110114 = true := by
  dsimp only [t110114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149286_ok]
  decide +kernel
def t110113 : CertTree := (.advance 8 10 t149285)
theorem t110113_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,9,0,8,2] [] [] t110113 = true := by
  dsimp only [t110113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149285_ok]
  decide +kernel
def t110112 : CertTree := (.conflictDup 4 6 8 10)
theorem t110112_ok : checkTreeNode 11 72 10 [3,4,0,5,1,9,0,0,8,2] [] [] t110112 = true := by
  decide +kernel
def t110111 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t110111_ok : checkTreeNode 11 72 10 [3,4,9,5,1,0,0,0,8,2] [] [] t110111 = true := by
  decide +kernel
def t110110 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t110110_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,0,0,8,2] [9] [] t110110 = true := by
  decide +kernel
def t110109 : CertTree := (.branch false t149281 [(2,t149282),(5,t149283),(6,t149284)])
theorem t110109_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,0,8,9,2] [] [] t110109 = true := by
  dsimp only [t110109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149281_ok,t149282_ok,t149283_ok,t149284_ok]
  decide +kernel
def t110108 : CertTree := (.branch false t149277 [(2,t149278),(5,t149279),(8,t149280)])
theorem t110108_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,9,8,0,2] [] [] t110108 = true := by
  dsimp only [t110108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149277_ok,t149278_ok,t149279_ok,t149280_ok]
  decide +kernel
def t110107 : CertTree := (.advance 4 6 t149276)
theorem t110107_ok : checkTreeNode 11 72 10 [3,4,0,5,1,9,0,8,0,2] [] [] t110107 = true := by
  dsimp only [t110107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149276_ok]
  decide +kernel
def t110106 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t110106_ok : checkTreeNode 11 72 10 [3,4,9,5,1,0,0,8,0,2] [] [] t110106 = true := by
  decide +kernel
def t110105 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t110105_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,0,8,0,2] [9] [] t110105 = true := by
  decide +kernel
def t110104 : CertTree := (.branch false t149272 [(2,t149273),(5,t149274),(7,t149275)])
theorem t110104_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,8,0,9,2] [] [] t110104 = true := by
  dsimp only [t110104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149272_ok,t149273_ok,t149274_ok,t149275_ok]
  decide +kernel
def t110103 : CertTree := (.branch false t149268 [(2,t149269),(5,t149270),(8,t149271)])
theorem t110103_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,8,9,0,2] [] [] t110103 = true := by
  dsimp only [t110103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149268_ok,t149269_ok,t149270_ok,t149271_ok]
  decide +kernel
def t110102 : CertTree := (.advance 4 6 t149267)
theorem t110102_ok : checkTreeNode 11 72 10 [3,4,0,5,1,9,8,0,0,2] [] [] t110102 = true := by
  dsimp only [t110102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149267_ok]
  decide +kernel
def t110101 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t110101_ok : checkTreeNode 11 72 10 [3,4,9,5,1,0,8,0,0,2] [] [] t110101 = true := by
  decide +kernel
def t110100 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t110100_ok : checkTreeNode 11 72 10 [3,4,0,5,1,0,8,0,0,2] [9] [] t110100 = true := by
  decide +kernel
def t110099 : CertTree := (.branch false t149262 [(3,t149263),(5,t149264),(6,t149265),(7,t149266)])
theorem t110099_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,0,0,6,2] [] [] t110099 = true := by
  dsimp only [t110099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149262_ok,t149263_ok,t149264_ok,t149265_ok,t149266_ok]
  decide +kernel
def t110098 : CertTree := (.branch false t149258 [(3,t149259),(5,t149260),(8,t149261)])
theorem t110098_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,8,6,0,2] [] [] t110098 = true := by
  dsimp only [t110098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149258_ok,t149259_ok,t149260_ok,t149261_ok]
  decide +kernel
def t110097 : CertTree := (.advance 8 10 t149257)
theorem t110097_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,6,0,8,2] [] [] t110097 = true := by
  dsimp only [t110097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149257_ok]
  decide +kernel
def t110096 : CertTree := (.branch false t149253 [(3,t149254),(5,t149255),(8,t149256)])
theorem t110096_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,6,8,0,2] [] [] t110096 = true := by
  dsimp only [t110096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149253_ok,t149254_ok,t149255_ok,t149256_ok]
  decide +kernel
def t70458 : CertTree := (.branch false t110110 [(2,t110111),(5,t110112),(6,t110113),(7,t110114)])
theorem t70458_ok : checkTreeNode 11 72 9 [3,4,0,5,1,0,0,0,8,2] [] [] t70458 = true := by
  dsimp only [t70458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110110_ok,t110111_ok,t110112_ok,t110113_ok,t110114_ok]
  decide +kernel
def t70457 : CertTree := (.branch false t110105 [(2,t110106),(5,t110107),(6,t110108),(8,t110109)])
theorem t70457_ok : checkTreeNode 11 72 9 [3,4,0,5,1,0,0,8,0,2] [] [] t70457 = true := by
  dsimp only [t70457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110105_ok,t110106_ok,t110107_ok,t110108_ok,t110109_ok]
  decide +kernel
def t70456 : CertTree := (.branch false t110100 [(2,t110101),(5,t110102),(7,t110103),(8,t110104)])
theorem t70456_ok : checkTreeNode 11 72 9 [3,4,0,5,1,0,8,0,0,2] [] [] t70456 = true := by
  dsimp only [t70456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110100_ok,t110101_ok,t110102_ok,t110103_ok,t110104_ok]
  decide +kernel
def t70455 : CertTree := (.dual 10004 [(667,p 0xaaaa90730839441c834618830c2),(2000,p 0x1544739c18c6),(1333,p 0x9a239ce),(667,p 0x264210)] [])
theorem t70455_ok : checkTreeNode 11 72 9 [3,4,0,5,1,8,0,0,0,2] [] [] t70455 = true := by
  decide +kernel
def t70454 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t70454_ok : checkTreeNode 11 72 9 [3,4,8,5,1,0,0,0,0,2] [] [] t70454 = true := by
  decide +kernel
def t70453 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t70453_ok : checkTreeNode 11 72 9 [3,4,0,5,1,0,0,0,0,2] [8] [] t70453 = true := by
  decide +kernel
def t70452 : CertTree := (.advance 1 3 t110099)
theorem t70452_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,0,0,6,2] [] [] t70452 = true := by
  dsimp only [t70452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110099_ok]
  decide +kernel
def t70451 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t70451_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,0,6,8,2] [] [] t70451 = true := by
  decide +kernel
def t70450 : CertTree := (.advance 1 3 t110098)
theorem t70450_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,8,6,0,2] [] [] t70450 = true := by
  dsimp only [t70450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110098_ok]
  decide +kernel
def t70449 : CertTree := (.conflictDup 1 3 4 6)
theorem t70449_ok : checkTreeNode 11 72 9 [3,4,5,0,1,8,0,6,0,2] [] [] t70449 = true := by
  decide +kernel
def t70448 : CertTree := (.conflictDup 1 3 3 5)
theorem t70448_ok : checkTreeNode 11 72 9 [3,4,5,8,1,0,0,6,0,2] [] [] t70448 = true := by
  decide +kernel
def t70447 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70447_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,0,6,0,2] [8] [] t70447 = true := by
  decide +kernel
def t70446 : CertTree := (.advance 1 3 t110097)
theorem t70446_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,0,8,2] [] [] t70446 = true := by
  dsimp only [t70446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110097_ok]
  decide +kernel
def t70445 : CertTree := (.advance 1 3 t110096)
theorem t70445_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,8,0,2] [] [] t70445 = true := by
  dsimp only [t70445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110096_ok]
  decide +kernel
def t70444 : CertTree := (.conflictDup 1 3 4 6)
theorem t70444_ok : checkTreeNode 11 72 9 [3,4,5,0,1,8,6,0,0,2] [] [] t70444 = true := by
  decide +kernel
def t70443 : CertTree := (.conflictDup 1 3 3 5)
theorem t70443_ok : checkTreeNode 11 72 9 [3,4,5,8,1,0,6,0,0,2] [] [] t70443 = true := by
  decide +kernel
def t70442 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t70442_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,6,0,0,2] [8] [] t70442 = true := by
  decide +kernel
def t38599 : CertTree := (.branch false t70453 [(2,t70454),(5,t70455),(6,t70456),(7,t70457),(8,t70458)])
theorem t38599_ok : checkTreeNode 11 72 8 [3,4,0,5,1,0,0,0,0,2] [] [] t38599 = true := by
  dsimp only [t38599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70453_ok,t70454_ok,t70455_ok,t70456_ok,t70457_ok,t70458_ok]
  decide +kernel
def t38598 : CertTree := (.advance 8 10 t70452)
theorem t38598_ok : checkTreeNode 11 72 8 [3,4,5,0,1,0,0,0,6,2] [] [] t38598 = true := by
  dsimp only [t38598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70452_ok]
  decide +kernel
def t38597 : CertTree := (.branch false t70447 [(3,t70448),(5,t70449),(6,t70450),(8,t70451)])
theorem t38597_ok : checkTreeNode 11 72 8 [3,4,5,0,1,0,0,6,0,2] [] [] t38597 = true := by
  dsimp only [t38597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70447_ok,t70448_ok,t70449_ok,t70450_ok,t70451_ok]
  decide +kernel
def t38596 : CertTree := (.branch false t70442 [(3,t70443),(5,t70444),(7,t70445),(8,t70446)])
theorem t38596_ok : checkTreeNode 11 72 8 [3,4,5,0,1,0,6,0,0,2] [] [] t38596 = true := by
  dsimp only [t38596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70442_ok,t70443_ok,t70444_ok,t70445_ok,t70446_ok]
  decide +kernel
def t18515 : CertTree := (.advance 0 2 t38599)
theorem t18515_ok : checkTreeNode 11 72 7 [3,4,0,5,1,0,0,0,0,2] [] [] t18515 = true := by
  dsimp only [t18515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38599_ok]
  decide +kernel
def t18514 : CertTree := (.advance 0 2 t38598)
theorem t18514_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,0,6,2] [] [] t18514 = true := by
  dsimp only [t18514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38598_ok]
  decide +kernel
def t18513 : CertTree := (.advance 0 2 t38597)
theorem t18513_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,6,0,2] [] [] t18513 = true := by
  dsimp only [t18513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38597_ok]
  decide +kernel
def t18512 : CertTree := (.advance 0 2 t38596)
theorem t18512_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,6,0,0,2] [] [] t18512 = true := by
  dsimp only [t18512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38596_ok]
  decide +kernel
def t18511 : CertTree := (.conflictDup 0 2 4 6)
theorem t18511_ok : checkTreeNode 11 72 7 [3,4,5,0,1,6,0,0,0,2] [] [] t18511 = true := by
  decide +kernel
def t18510 : CertTree := (.conflictDup 0 2 3 5)
theorem t18510_ok : checkTreeNode 11 72 7 [3,4,5,6,1,0,0,0,0,2] [] [] t18510 = true := by
  decide +kernel
def t18509 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18509_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,0,0,0,2] [6] [] t18509 = true := by
  decide +kernel
def t6743 : CertTree := (.advance 3 5 t18515)
theorem t6743_ok : checkTreeNode 11 72 6 [3,4,0,5,1,0,0,0,0,2] [] [] t6743 = true := by
  dsimp only [t6743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18515_ok]
  decide +kernel
def t6742 : CertTree := (.branch false t18509 [(3,t18510),(5,t18511),(6,t18512),(7,t18513),(8,t18514)])
theorem t6742_ok : checkTreeNode 11 72 6 [3,4,5,0,1,0,0,0,0,2] [] [] t6742 = true := by
  dsimp only [t6742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18509_ok,t18510_ok,t18511_ok,t18512_ok,t18513_ok,t18514_ok]
  decide +kernel
end Pure11L72
