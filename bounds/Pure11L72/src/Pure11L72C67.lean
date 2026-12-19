import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208316 : CertTree := (.conflictDup 0 3 7 9)
theorem t208316_ok : checkTreeNode 11 72 14 [1,8,10,2,0,3,4,13,6,5] [] [] t208316 = true := by
  decide +kernel
def t208315 : CertTree := (.conflictDup 1 4 4 7)
theorem t208315_ok : checkTreeNode 11 72 14 [1,8,10,2,13,3,4,0,6,5] [] [] t208315 = true := by
  decide +kernel
def t208314 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208314_ok : checkTreeNode 11 72 14 [1,8,10,2,0,3,4,0,6,5] [13] [] t208314 = true := by
  decide +kernel
def t208313 : CertTree := (.conflictDup 1 3 7 9)
theorem t208313_ok : checkTreeNode 11 72 14 [1,8,10,2,0,3,4,13,5,6] [] [] t208313 = true := by
  decide +kernel
def t208312 : CertTree := (.conflictDup 1 4 4 7)
theorem t208312_ok : checkTreeNode 11 72 14 [1,8,10,2,13,3,4,0,5,6] [] [] t208312 = true := by
  decide +kernel
def t208311 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208311_ok : checkTreeNode 11 72 14 [1,8,10,2,0,3,4,0,5,6] [13] [] t208311 = true := by
  decide +kernel
def t185169 : CertTree := (.branch false t208314 [(4,t208315),(7,t208316)])
theorem t185169_ok : checkTreeNode 11 72 13 [1,8,10,2,0,3,4,0,6,5] [] [] t185169 = true := by
  dsimp only [t185169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208314_ok,t208315_ok,t208316_ok]
  decide +kernel
def t185168 : CertTree := (.branch false t208311 [(4,t208312),(7,t208313)])
theorem t185168_ok : checkTreeNode 11 72 13 [1,8,10,2,0,3,4,0,5,6] [] [] t185168 = true := by
  dsimp only [t185168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208311_ok,t208312_ok,t208313_ok]
  decide +kernel
def t153341 : CertTree := (.advance 2 4 t185169)
theorem t153341_ok : checkTreeNode 11 72 12 [1,8,10,2,0,3,4,0,6,5] [] [] t153341 = true := by
  dsimp only [t153341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185169_ok]
  decide +kernel
def t153340 : CertTree := (.advance 2 4 t185168)
theorem t153340_ok : checkTreeNode 11 72 12 [1,8,10,2,0,3,4,0,5,6] [] [] t153340 = true := by
  dsimp only [t153340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185168_ok]
  decide +kernel
def t115499 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t115499_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,10,4,5,6] [] [] t115499 = true := by
  decide +kernel
def t115498 : CertTree := (.conflictDup 3 6 7 10)
theorem t115498_ok : checkTreeNode 11 72 11 [1,7,0,2,10,3,0,4,5,6] [] [] t115498 = true := by
  decide +kernel
def t115497 : CertTree := (.dual 10001 [(769,p 0x2641cc3462902946),(769,p 0x1320e61a3148),(770,p 0x111ce61a3148)] [])
theorem t115497_ok : checkTreeNode 11 72 11 [1,7,10,2,0,3,0,4,5,6] [] [] t115497 = true := by
  decide +kernel
def t115496 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115496_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,0,4,5,6] [10] [] t115496 = true := by
  decide +kernel
def t115495 : CertTree := (.conflictDup 5 7 8 10)
theorem t115495_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,10,4,5,8] [] [] t115495 = true := by
  decide +kernel
def t115494 : CertTree := (.conflictDup 4 6 8 10)
theorem t115494_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,0,4,5,8] [] [] t115494 = true := by
  decide +kernel
def t115493 : CertTree := (.conflictDup 0 3 7 10)
theorem t115493_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,0,4,5,8] [] [] t115493 = true := by
  decide +kernel
def t115492 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115492_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,0,4,5,8] [10] [] t115492 = true := by
  decide +kernel
def t115491 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t115491_ok : checkTreeNode 11 72 11 [1,8,0,2,0,3,4,10,6,5] [] [] t115491 = true := by
  decide +kernel
def t115490 : CertTree := (.dual 15 [(1,p 0x15290714830a41452083c718838c2)] [])
theorem t115490_ok : checkTreeNode 11 72 11 [1,8,0,2,10,3,4,0,6,5] [] [] t115490 = true := by
  decide +kernel
def t115489 : CertTree := (.advance 8 10 t153341)
theorem t115489_ok : checkTreeNode 11 72 11 [1,8,10,2,0,3,4,0,6,5] [] [] t115489 = true := by
  dsimp only [t115489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153341_ok]
  decide +kernel
def t115488 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115488_ok : checkTreeNode 11 72 11 [1,8,0,2,0,3,4,0,6,5] [10] [] t115488 = true := by
  decide +kernel
def t115487 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t115487_ok : checkTreeNode 11 72 11 [1,8,0,2,0,3,4,10,5,6] [] [] t115487 = true := by
  decide +kernel
def t115486 : CertTree := (.dual 10004 [(667,p 0x15290714830a41442083c618830c2),(1333,p 0x842018c6)] [])
theorem t115486_ok : checkTreeNode 11 72 11 [1,8,0,2,10,3,4,0,5,6] [] [] t115486 = true := by
  decide +kernel
def t115485 : CertTree := (.advance 8 10 t153340)
theorem t115485_ok : checkTreeNode 11 72 11 [1,8,10,2,0,3,4,0,5,6] [] [] t115485 = true := by
  dsimp only [t115485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153340_ok]
  decide +kernel
def t115484 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115484_ok : checkTreeNode 11 72 11 [1,8,0,2,0,3,4,0,5,6] [10] [] t115484 = true := by
  decide +kernel
def t76980 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t76980_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,9,4,6,5] [] [] t76980 = true := by
  decide +kernel
def t76979 : CertTree := (.conflictDup 3 5 8 10)
theorem t76979_ok : checkTreeNode 11 72 10 [1,7,0,2,9,3,0,4,6,5] [] [] t76979 = true := by
  decide +kernel
def t76978 : CertTree := (.conflictDup 2 4 8 10)
theorem t76978_ok : checkTreeNode 11 72 10 [1,7,9,2,0,3,0,4,6,5] [] [] t76978 = true := by
  decide +kernel
def t76977 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76977_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,4,6,5] [9] [] t76977 = true := by
  decide +kernel
def t76976 : CertTree := (.conflictDup 6 8 8 10)
theorem t76976_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,9,4,8,5] [] [] t76976 = true := by
  decide +kernel
def t76975 : CertTree := (.conflictDup 4 6 7 9)
theorem t76975_ok : checkTreeNode 11 72 10 [1,6,0,2,9,3,0,4,8,5] [] [] t76975 = true := by
  decide +kernel
def t76974 : CertTree := (.conflictDup 1 4 7 10)
theorem t76974_ok : checkTreeNode 11 72 10 [1,6,9,2,0,3,0,4,8,5] [] [] t76974 = true := by
  decide +kernel
def t76973 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76973_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,4,8,5] [9] [] t76973 = true := by
  decide +kernel
def t76972 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t76972_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,4,9,5] [] [] t76972 = true := by
  decide +kernel
def t76971 : CertTree := (.conflictDup 4 6 6 8)
theorem t76971_ok : checkTreeNode 11 72 10 [1,6,0,2,9,3,8,4,0,5] [] [] t76971 = true := by
  decide +kernel
def t76970 : CertTree := (.conflictDup 1 3 5 8)
theorem t76970_ok : checkTreeNode 11 72 10 [1,6,9,2,0,3,8,4,0,5] [] [] t76970 = true := by
  decide +kernel
def t76969 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76969_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,4,0,5] [9] [] t76969 = true := by
  decide +kernel
def t76968 : CertTree := (.conflictDup 3 6 7 9)
theorem t76968_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,4,9,5] [] [] t76968 = true := by
  decide +kernel
def t76967 : CertTree := (.conflictDup 3 6 6 8)
theorem t76967_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,9,4,0,5] [] [] t76967 = true := by
  decide +kernel
def t76966 : CertTree := (.conflictDup 2 4 4 6)
theorem t76966_ok : checkTreeNode 11 72 10 [1,6,9,2,8,3,0,4,0,5] [] [] t76966 = true := by
  decide +kernel
def t76965 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76965_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,4,0,5] [9] [] t76965 = true := by
  decide +kernel
def t76964 : CertTree := (.branch false t115496 [(2,t115497),(4,t115498),(6,t115499)])
theorem t76964_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,4,5,6] [] [] t76964 = true := by
  dsimp only [t76964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115496_ok,t115497_ok,t115498_ok,t115499_ok]
  decide +kernel
def t76963 : CertTree := (.branch false t115492 [(2,t115493),(4,t115494),(6,t115495)])
theorem t76963_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,4,5,8] [] [] t76963 = true := by
  dsimp only [t76963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115492_ok,t115493_ok,t115494_ok,t115495_ok]
  decide +kernel
def t76962 : CertTree := (.conflictDup 5 7 7 9)
theorem t76962_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,4,8,7] [] [] t76962 = true := by
  decide +kernel
def t76961 : CertTree := (.conflictDup 4 6 7 9)
theorem t76961_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,4,8,7] [] [] t76961 = true := by
  decide +kernel
def t76960 : CertTree := (.conflictDup 0 3 8 10)
theorem t76960_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,4,8,7] [] [] t76960 = true := by
  decide +kernel
def t76959 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76959_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,4,8,7] [9] [] t76959 = true := by
  decide +kernel
def t76958 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t76958_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,4,7,8] [] [] t76958 = true := by
  decide +kernel
def t76957 : CertTree := (.conflictDup 3 5 7 9)
theorem t76957_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,4,7,8] [] [] t76957 = true := by
  decide +kernel
def t76956 : CertTree := (.conflictDup 0 3 8 10)
theorem t76956_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,4,7,8] [] [] t76956 = true := by
  decide +kernel
def t76955 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76955_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,4,7,8] [9] [] t76955 = true := by
  decide +kernel
def t76954 : CertTree := (.branch false t115488 [(2,t115489),(4,t115490),(7,t115491)])
theorem t76954_ok : checkTreeNode 11 72 10 [1,8,0,2,0,3,4,0,6,5] [] [] t76954 = true := by
  dsimp only [t76954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115488_ok,t115489_ok,t115490_ok,t115491_ok]
  decide +kernel
def t76953 : CertTree := (.branch false t115484 [(2,t115485),(4,t115486),(7,t115487)])
theorem t76953_ok : checkTreeNode 11 72 10 [1,8,0,2,0,3,4,0,5,6] [] [] t76953 = true := by
  dsimp only [t76953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115484_ok,t115485_ok,t115486_ok,t115487_ok]
  decide +kernel
def t43868 : CertTree := (.branch false t76977 [(2,t76978),(4,t76979),(6,t76980)])
theorem t43868_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,4,6,5] [] [] t43868 = true := by
  dsimp only [t43868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76977_ok,t76978_ok,t76979_ok,t76980_ok]
  decide +kernel
def t43867 : CertTree := (.branch false t76973 [(2,t76974),(4,t76975),(6,t76976)])
theorem t43867_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,4,8,5] [] [] t43867 = true := by
  dsimp only [t43867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76973_ok,t76974_ok,t76975_ok,t76976_ok]
  decide +kernel
def t43866 : CertTree := (.branch false t76969 [(2,t76970),(4,t76971),(8,t76972)])
theorem t43866_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,4,0,5] [] [] t43866 = true := by
  dsimp only [t43866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76969_ok,t76970_ok,t76971_ok,t76972_ok]
  decide +kernel
def t43865 : CertTree := (.branch false t76965 [(2,t76966),(6,t76967),(8,t76968)])
theorem t43865_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,4,0,5] [] [] t43865 = true := by
  dsimp only [t43865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76965_ok,t76966_ok,t76967_ok,t76968_ok]
  decide +kernel
def t43864 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43864_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,4,0,5] [] [] t43864 = true := by
  decide +kernel
def t43863 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43863_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,4,0,5] [8] [] t43863 = true := by
  decide +kernel
def t43862 : CertTree := (.advance 7 9 t76964)
theorem t43862_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,4,5,6] [] [] t43862 = true := by
  dsimp only [t43862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76964_ok]
  decide +kernel
def t43861 : CertTree := (.advance 7 9 t76963)
theorem t43861_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,4,5,8] [] [] t43861 = true := by
  dsimp only [t43861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76963_ok]
  decide +kernel
def t43860 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43860_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,4,5,0] [] [] t43860 = true := by
  decide +kernel
def t43859 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839441c834618830c2),(6667,p 0x5294)] [])
theorem t43859_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,4,5,0] [] [] t43859 = true := by
  decide +kernel
def t43858 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43858_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,4,5,0] [] [] t43858 = true := by
  decide +kernel
def t43857 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43857_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,4,5,0] [8] [] t43857 = true := by
  decide +kernel
def t43856 : CertTree := (.branch false t76959 [(2,t76960),(4,t76961),(6,t76962)])
theorem t43856_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,4,8,7] [] [] t43856 = true := by
  dsimp only [t43856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76959_ok,t76960_ok,t76961_ok,t76962_ok]
  decide +kernel
def t43855 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t43855_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,4,0,7] [] [] t43855 = true := by
  decide +kernel
def t43854 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t43854_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,4,0,7] [] [] t43854 = true := by
  decide +kernel
def t43853 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43853_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,4,0,7] [] [] t43853 = true := by
  decide +kernel
def t43852 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43852_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,4,0,7] [8] [] t43852 = true := by
  decide +kernel
def t43851 : CertTree := (.branch false t76955 [(2,t76956),(4,t76957),(6,t76958)])
theorem t43851_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,4,7,8] [] [] t43851 = true := by
  dsimp only [t43851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76955_ok,t76956_ok,t76957_ok,t76958_ok]
  decide +kernel
def t43850 : CertTree := (.conflictDup 5 7 7 9)
theorem t43850_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,4,7,0] [] [] t43850 = true := by
  decide +kernel
def t43849 : CertTree := (.conflictDup 4 6 7 9)
theorem t43849_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,4,7,0] [] [] t43849 = true := by
  decide +kernel
def t43848 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t43848_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,4,7,0] [] [] t43848 = true := by
  decide +kernel
def t43847 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43847_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,4,7,0] [8] [] t43847 = true := by
  decide +kernel
def t43846 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t43846_ok : checkTreeNode 11 72 9 [1,0,0,2,0,3,4,8,6,5] [] [] t43846 = true := by
  decide +kernel
def t43845 : CertTree := (.conflictDup 4 6 8 10)
theorem t43845_ok : checkTreeNode 11 72 9 [1,0,0,2,8,3,4,0,6,5] [] [] t43845 = true := by
  decide +kernel
def t43844 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t43844_ok : checkTreeNode 11 72 9 [1,0,8,2,0,3,4,0,6,5] [] [] t43844 = true := by
  decide +kernel
def t43843 : CertTree := (.advance 0 2 t76954)
theorem t43843_ok : checkTreeNode 11 72 9 [1,8,0,2,0,3,4,0,6,5] [] [] t43843 = true := by
  dsimp only [t43843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76954_ok]
  decide +kernel
def t43842 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t43842_ok : checkTreeNode 11 72 9 [1,0,0,2,0,3,4,0,6,5] [8] [] t43842 = true := by
  decide +kernel
def t43841 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t43841_ok : checkTreeNode 11 72 9 [1,0,0,2,0,3,4,8,5,6] [] [] t43841 = true := by
  decide +kernel
def t43840 : CertTree := (.conflictDup 4 6 8 10)
theorem t43840_ok : checkTreeNode 11 72 9 [1,0,0,2,8,3,4,0,5,6] [] [] t43840 = true := by
  decide +kernel
def t43839 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t43839_ok : checkTreeNode 11 72 9 [1,0,8,2,0,3,4,0,5,6] [] [] t43839 = true := by
  decide +kernel
def t43838 : CertTree := (.advance 0 2 t76953)
theorem t43838_ok : checkTreeNode 11 72 9 [1,8,0,2,0,3,4,0,5,6] [] [] t43838 = true := by
  dsimp only [t43838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76953_ok]
  decide +kernel
def t43837 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t43837_ok : checkTreeNode 11 72 9 [1,0,0,2,0,3,4,0,5,6] [8] [] t43837 = true := by
  decide +kernel
def t21396 : CertTree := (.conflictDup 6 8 8 10)
theorem t21396_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,4,6,5] [] [] t21396 = true := by
  decide +kernel
def t21395 : CertTree := (.conflictDup 4 6 7 9)
theorem t21395_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,4,6,5] [] [] t21395 = true := by
  decide +kernel
def t21394 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t21394_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,4,6,5] [] [] t21394 = true := by
  decide +kernel
def t21393 : CertTree := (.advance 0 2 t43868)
theorem t21393_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,4,6,5] [] [] t21393 = true := by
  dsimp only [t21393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43868_ok]
  decide +kernel
def t21392 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21392_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,4,6,5] [7] [] t21392 = true := by
  decide +kernel
def t21391 : CertTree := (.branch false t43863 [(2,t43864),(4,t43865),(6,t43866),(8,t43867)])
theorem t21391_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,4,0,5] [] [] t21391 = true := by
  dsimp only [t21391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43863_ok,t43864_ok,t43865_ok,t43866_ok,t43867_ok]
  decide +kernel
def t21390 : CertTree := (.conflictDup 6 8 8 10)
theorem t21390_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,4,5,6] [] [] t21390 = true := by
  decide +kernel
def t21389 : CertTree := (.conflictDup 3 5 7 9)
theorem t21389_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,4,5,6] [] [] t21389 = true := by
  decide +kernel
def t21388 : CertTree := (.conflictDup 2 4 7 9)
theorem t21388_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,4,5,6] [] [] t21388 = true := by
  decide +kernel
def t21387 : CertTree := (.advance 0 2 t43862)
theorem t21387_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,4,5,6] [] [] t21387 = true := by
  dsimp only [t21387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43862_ok]
  decide +kernel
def t21386 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21386_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,4,5,6] [7] [] t21386 = true := by
  decide +kernel
def t21385 : CertTree := (.branch false t43857 [(2,t43858),(4,t43859),(6,t43860),(9,t43861)])
theorem t21385_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,4,5,0] [] [] t21385 = true := by
  dsimp only [t21385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43857_ok,t43858_ok,t43859_ok,t43860_ok,t43861_ok]
  decide +kernel
def t21384 : CertTree := (.branch false t43852 [(2,t43853),(4,t43854),(6,t43855),(8,t43856)])
theorem t21384_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,4,0,7] [] [] t21384 = true := by
  dsimp only [t21384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43852_ok,t43853_ok,t43854_ok,t43855_ok,t43856_ok]
  decide +kernel
def t21383 : CertTree := (.branch false t43847 [(2,t43848),(4,t43849),(6,t43850),(9,t43851)])
theorem t21383_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,4,7,0] [] [] t21383 = true := by
  dsimp only [t21383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43847_ok,t43848_ok,t43849_ok,t43850_ok,t43851_ok]
  decide +kernel
def t21382 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21382_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,7,4,0,0] [] [] t21382 = true := by
  decide +kernel
def t21381 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21381_ok : checkTreeNode 11 72 8 [1,5,0,2,7,3,0,4,0,0] [] [] t21381 = true := by
  decide +kernel
def t21380 : CertTree := (.dual 10001 [(833,p 0x55529282a49cc3462903146),(834,p 0x55529282641cc3462902946)] [])
theorem t21380_ok : checkTreeNode 11 72 8 [1,5,7,2,0,3,0,4,0,0] [] [] t21380 = true := by
  decide +kernel
def t21379 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21379_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,4,0,0] [7] [] t21379 = true := by
  decide +kernel
def t21378 : CertTree := (.branch false t43842 [(1,t43843),(2,t43844),(4,t43845),(7,t43846)])
theorem t21378_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,4,0,6,5] [] [] t21378 = true := by
  dsimp only [t21378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43842_ok,t43843_ok,t43844_ok,t43845_ok,t43846_ok]
  decide +kernel
def t21377 : CertTree := (.branch false t43837 [(1,t43838),(2,t43839),(4,t43840),(7,t43841)])
theorem t21377_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,4,0,5,6] [] [] t21377 = true := by
  dsimp only [t21377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43837_ok,t43838_ok,t43839_ok,t43840_ok,t43841_ok]
  decide +kernel
def t7938 : CertTree := (.branch false t21392 [(1,t21393),(2,t21394),(4,t21395),(6,t21396)])
theorem t7938_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,4,6,5] [] [] t7938 = true := by
  dsimp only [t7938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21392_ok,t21393_ok,t21394_ok,t21395_ok,t21396_ok]
  decide +kernel
def t7937 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c4472906962882),(535,p 0xa94940a49c524c4472905922082),(179,p 0x54a4a0524e3c62905922082),(536,p 0x54a4a0524e3c62904922082)] [])
theorem t7937_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,4,0,5] [] [] t7937 = true := by
  decide +kernel
def t7936 : CertTree := (.dual 9999 [(118,p 0xa94941528e614728a39079a3082),(558,p 0xa94941528e610728839069a3082),(883,p 0xa92940739c48a1082),(412,p 0x52521ce70a1082),(323,p 0x29290a1082)] [])
theorem t7936_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,4,0,5] [] [] t7936 = true := by
  decide +kernel
def t7935 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t7935_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,4,0,5] [] [] t7935 = true := by
  decide +kernel
def t7934 : CertTree := (.advance 0 2 t21391)
theorem t7934_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,4,0,5] [] [] t7934 = true := by
  dsimp only [t7934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21391_ok]
  decide +kernel
def t7933 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t7933_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,4,0,5] [6] [] t7933 = true := by
  decide +kernel
def t7932 : CertTree := (.branch false t21386 [(1,t21387),(2,t21388),(4,t21389),(6,t21390)])
theorem t7932_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,4,5,6] [] [] t7932 = true := by
  dsimp only [t7932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21386_ok,t21387_ok,t21388_ok,t21389_ok,t21390_ok]
  decide +kernel
def t7931 : CertTree := (.conflictDup 5 7 7 9)
theorem t7931_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,4,5,0] [] [] t7931 = true := by
  decide +kernel
def t7930 : CertTree := (.conflictDup 4 6 7 9)
theorem t7930_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,4,5,0] [] [] t7930 = true := by
  decide +kernel
def t7929 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7929_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,4,5,0] [] [] t7929 = true := by
  decide +kernel
def t7928 : CertTree := (.advance 0 2 t21385)
theorem t7928_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,4,5,0] [] [] t7928 = true := by
  dsimp only [t7928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21385_ok]
  decide +kernel
def t7927 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t7927_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,4,5,0] [6] [] t7927 = true := by
  decide +kernel
def t7926 : CertTree := (.branch false t21379 [(2,t21380),(4,t21381),(6,t21382),(8,t21383),(9,t21384)])
theorem t7926_ok : checkTreeNode 11 72 7 [1,5,0,2,0,3,0,4,0,0] [] [] t7926 = true := by
  dsimp only [t7926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21379_ok,t21380_ok,t21381_ok,t21382_ok,t21383_ok,t21384_ok]
  decide +kernel
def t7925 : CertTree := (.advance 5 7 t21378)
theorem t7925_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,0,6,5] [] [] t7925 = true := by
  dsimp only [t7925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21378_ok]
  decide +kernel
def t7924 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c4472906962882),(535,p 0xa94940a49c524c4472905922082),(179,p 0x54a4a0524e3c62905922082),(536,p 0x54a4a0524e3c62904922082)] [])
theorem t7924_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,6,0,5] [] [] t7924 = true := by
  decide +kernel
def t7923 : CertTree := (.dual 10001 [(171,p 0xaaa520e290614828a41079a3082),(641,p 0xaaa520e250610828841069a3082),(43,p 0x54a42048a1082),(897,p 0x1521080a1082)] [])
theorem t7923_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,4,0,0,5] [] [] t7923 = true := by
  decide +kernel
def t7922 : CertTree := (.dual 10001 [(159,p 0xaaa520e29061e39481ca31e3882),(952,p 0xaaa520e29061e394818a3122082),(1111,p 0x25290a1082)] [])
theorem t7922_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,4,0,0,5] [] [] t7922 = true := by
  decide +kernel
def t7921 : CertTree := (.conflictDup 0 2 5 7)
theorem t7921_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,4,0,0,5] [] [] t7921 = true := by
  decide +kernel
def t7920 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t7920_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,0,0,5] [6] [] t7920 = true := by
  decide +kernel
def t7919 : CertTree := (.advance 5 7 t21377)
theorem t7919_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,0,5,6] [] [] t7919 = true := by
  dsimp only [t7919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21377_ok]
  decide +kernel
def t7918 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t7918_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,6,5,0] [] [] t7918 = true := by
  decide +kernel
def t7917 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t7917_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,4,0,5,0] [] [] t7917 = true := by
  decide +kernel
def t7916 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t7916_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,4,0,5,0] [] [] t7916 = true := by
  decide +kernel
def t7915 : CertTree := (.conflictDup 0 2 5 7)
theorem t7915_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,4,0,5,0] [] [] t7915 = true := by
  decide +kernel
def t7914 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t7914_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,4,0,5,0] [6] [] t7914 = true := by
  decide +kernel
def t2289 : CertTree := (.branch false t7933 [(1,t7934),(2,t7935),(4,t7936),(6,t7937),(8,t7938)])
theorem t2289_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,4,0,5] [] [] t2289 = true := by
  dsimp only [t2289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7933_ok,t7934_ok,t7935_ok,t7936_ok,t7937_ok,t7938_ok]
  decide +kernel
def t2288 : CertTree := (.branch false t7927 [(1,t7928),(2,t7929),(4,t7930),(6,t7931),(9,t7932)])
theorem t2288_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,4,5,0] [] [] t2288 = true := by
  dsimp only [t2288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7927_ok,t7928_ok,t7929_ok,t7930_ok,t7931_ok,t7932_ok]
  decide +kernel
def t2287 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2287_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,5,4,0,0] [] [] t2287 = true := by
  decide +kernel
def t2286 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2286_ok : checkTreeNode 11 72 6 [1,0,0,2,5,3,0,4,0,0] [] [] t2286 = true := by
  decide +kernel
def t2285 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2285_ok : checkTreeNode 11 72 6 [1,0,5,2,0,3,0,4,0,0] [] [] t2285 = true := by
  decide +kernel
def t2284 : CertTree := (.advance 0 2 t7926)
theorem t2284_ok : checkTreeNode 11 72 6 [1,5,0,2,0,3,0,4,0,0] [] [] t2284 = true := by
  dsimp only [t2284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7926_ok]
  decide +kernel
def t2283 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2283_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,4,0,0] [5] [] t2283 = true := by
  decide +kernel
def t2282 : CertTree := (.branch false t7920 [(1,t7921),(2,t7922),(4,t7923),(7,t7924),(8,t7925)])
theorem t2282_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,4,0,0,5] [] [] t2282 = true := by
  dsimp only [t2282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7920_ok,t7921_ok,t7922_ok,t7923_ok,t7924_ok,t7925_ok]
  decide +kernel
def t2281 : CertTree := (.branch false t7914 [(1,t7915),(2,t7916),(4,t7917),(7,t7918),(9,t7919)])
theorem t2281_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,4,0,5,0] [] [] t2281 = true := by
  dsimp only [t2281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7914_ok,t7915_ok,t7916_ok,t7917_ok,t7918_ok,t7919_ok]
  decide +kernel
def t2280 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2280_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,4,5,0,0] [] [] t2280 = true := by
  decide +kernel
def t2279 : CertTree := (.conflictDup 3 5 5 7)
theorem t2279_ok : checkTreeNode 11 72 6 [1,0,0,2,5,3,4,0,0,0] [] [] t2279 = true := by
  decide +kernel
def t2278 : CertTree := (.conflictDup 2 4 5 7)
theorem t2278_ok : checkTreeNode 11 72 6 [1,0,5,2,0,3,4,0,0,0] [] [] t2278 = true := by
  decide +kernel
def t2277 : CertTree := (.dual 16 [(1,p 0x2aaaa520e29061e394834418820c2),(1,p 0x2aaaa4a0e25061e394834418820c2),(2,p 0x2a4a52),(6,p 0x5294)] [])
theorem t2277_ok : checkTreeNode 11 72 6 [1,5,0,2,0,3,4,0,0,0] [] [] t2277 = true := by
  decide +kernel
def t2276 : CertTree := (.dual 30 [(1,p 0x55554a41c520c4472906962882),(2,p 0x55554a41c420c3c62905922082),(2,p 0xaaa521034529038e1882),(1,p 0x2a525214a50a1082),(9,p 0x5294)] [])
theorem t2276_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,4,0,0,0] [5] [] t2276 = true := by
  decide +kernel
def t470 : CertTree := (.branch false t2283 [(1,t2284),(2,t2285),(4,t2286),(6,t2287),(8,t2288),(9,t2289)])
theorem t470_ok : checkTreeNode 11 72 5 [1,0,0,2,0,3,0,4,0,0] [] [] t470 = true := by
  dsimp only [t470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2283_ok,t2284_ok,t2285_ok,t2286_ok,t2287_ok,t2288_ok,t2289_ok]
  decide +kernel
def t469 : CertTree := (.branch false t2276 [(1,t2277),(2,t2278),(4,t2279),(7,t2280),(8,t2281),(9,t2282)])
theorem t469_ok : checkTreeNode 11 72 5 [1,0,0,2,0,3,4,0,0,0] [] [] t469 = true := by
  dsimp only [t469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2276_ok,t2277_ok,t2278_ok,t2279_ok,t2280_ok,t2281_ok,t2282_ok]
  decide +kernel
end Pure11L72
