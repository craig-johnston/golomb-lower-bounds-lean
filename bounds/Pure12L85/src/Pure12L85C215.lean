import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189783 : CertTree := (.conflictDup 5 8 8 11)
theorem t189783_ok : checkTreeNode 12 85 14 [1,6,0,4,12,10,9,2,13,5,3] [] [] t189783 = true := by
  decide +kernel
def t189782 : CertTree := (.conflictDup 1 3 5 7)
theorem t189782_ok : checkTreeNode 12 85 14 [1,6,13,4,12,10,9,2,0,5,3] [] [] t189782 = true := by
  decide +kernel
def t189781 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189781_ok : checkTreeNode 12 85 14 [1,6,0,4,12,10,9,2,0,5,3] [13] [] t189781 = true := by
  decide +kernel
def t189780 : CertTree := (.conflictDup 5 8 8 11)
theorem t189780_ok : checkTreeNode 12 85 14 [1,6,0,4,11,9,10,2,13,5,3] [] [] t189780 = true := by
  decide +kernel
def t189779 : CertTree := (.conflictDup 1 3 5 7)
theorem t189779_ok : checkTreeNode 12 85 14 [1,6,13,4,11,9,10,2,0,5,3] [] [] t189779 = true := by
  decide +kernel
def t189778 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189778_ok : checkTreeNode 12 85 14 [1,6,0,4,11,9,10,2,0,5,3] [13] [] t189778 = true := by
  decide +kernel
def t163605 : CertTree := (.conflictDup 3 6 8 10)
theorem t163605_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,2,12,5,3] [] [] t163605 = true := by
  decide +kernel
def t163604 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163604_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,12,2,0,5,3] [] [] t163604 = true := by
  decide +kernel
def t163603 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t163603_ok : checkTreeNode 12 85 13 [1,9,12,4,7,6,0,2,0,5,3] [] [] t163603 = true := by
  decide +kernel
def t163602 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163602_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,2,0,5,3] [12] [] t163602 = true := by
  decide +kernel
def t163601 : CertTree := (.conflictDup 5 7 7 10)
theorem t163601_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,9,2,12,5,3] [] [] t163601 = true := by
  decide +kernel
def t163600 : CertTree := (.branch false t189781 [(2,t189782),(8,t189783)])
theorem t163600_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,9,2,0,5,3] [] [] t163600 = true := by
  dsimp only [t163600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189781_ok,t189782_ok,t189783_ok]
  decide +kernel
def t163599 : CertTree := (.conflictDup 0 3 5 7)
theorem t163599_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,9,2,0,5,3] [] [] t163599 = true := by
  decide +kernel
def t163598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163598_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,9,2,0,5,3] [12] [] t163598 = true := by
  decide +kernel
def t163597 : CertTree := (.conflictDup 1 4 8 11)
theorem t163597_ok : checkTreeNode 12 85 13 [1,6,10,4,0,0,9,2,12,5,3] [] [] t163597 = true := by
  decide +kernel
def t163596 : CertTree := (.conflictDup 0 4 5 7)
theorem t163596_ok : checkTreeNode 12 85 13 [1,6,10,4,0,12,9,2,0,5,3] [] [] t163596 = true := by
  decide +kernel
def t163595 : CertTree := (.conflictDup 1 3 3 5)
theorem t163595_ok : checkTreeNode 12 85 13 [1,6,10,4,12,0,9,2,0,5,3] [] [] t163595 = true := by
  decide +kernel
def t163594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163594_ok : checkTreeNode 12 85 13 [1,6,10,4,0,0,9,2,0,5,3] [12] [] t163594 = true := by
  decide +kernel
def t163593 : CertTree := (.branch false t189778 [(2,t189779),(8,t189780)])
theorem t163593_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,10,2,0,5,3] [] [] t163593 = true := by
  dsimp only [t163593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189778_ok,t189779_ok,t189780_ok]
  decide +kernel
def t163592 : CertTree := (.conflictDup 5 7 8 11)
theorem t163592_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,11,2,12,5,3] [] [] t163592 = true := by
  decide +kernel
def t163591 : CertTree := (.conflictDup 1 4 5 8)
theorem t163591_ok : checkTreeNode 12 85 13 [1,6,12,4,10,9,11,2,0,5,3] [] [] t163591 = true := by
  decide +kernel
def t163590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163590_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,11,2,0,5,3] [12] [] t163590 = true := by
  decide +kernel
def t125987 : CertTree := (.branch false t163602 [(2,t163603),(6,t163604),(8,t163605)])
theorem t125987_ok : checkTreeNode 12 85 12 [1,9,0,4,7,6,0,2,0,5,3] [] [] t125987 = true := by
  dsimp only [t125987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163602_ok,t163603_ok,t163604_ok,t163605_ok]
  decide +kernel
def t125986 : CertTree := (.branch false t163598 [(2,t163599),(4,t163600),(8,t163601)])
theorem t125986_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,2,0,5,3] [] [] t125986 = true := by
  dsimp only [t125986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163598_ok,t163599_ok,t163600_ok,t163601_ok]
  decide +kernel
def t125985 : CertTree := (.branch false t163594 [(4,t163595),(5,t163596),(8,t163597)])
theorem t125985_ok : checkTreeNode 12 85 12 [1,6,10,4,0,0,9,2,0,5,3] [] [] t125985 = true := by
  dsimp only [t125985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163594_ok,t163595_ok,t163596_ok,t163597_ok]
  decide +kernel
def t125984 : CertTree := (.conflictDup 5 7 8 11)
theorem t125984_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,2,11,5,3] [] [] t125984 = true := by
  decide +kernel
def t125983 : CertTree := (.advance 6 8 t163593)
theorem t125983_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,10,2,0,5,3] [] [] t125983 = true := by
  dsimp only [t125983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163593_ok]
  decide +kernel
def t125982 : CertTree := (.conflictDup 1 4 5 8)
theorem t125982_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,10,2,0,5,3] [] [] t125982 = true := by
  decide +kernel
def t125981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125981_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,2,0,5,3] [11] [] t125981 = true := by
  decide +kernel
def t125980 : CertTree := (.conflictDup 4 6 8 11)
theorem t125980_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,2,11,5,3] [] [] t125980 = true := by
  decide +kernel
def t125979 : CertTree := (.branch false t163590 [(2,t163591),(8,t163592)])
theorem t125979_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,11,2,0,5,3] [] [] t125979 = true := by
  dsimp only [t125979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163590_ok,t163591_ok,t163592_ok]
  decide +kernel
def t125978 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t125978_ok : checkTreeNode 12 85 12 [1,6,11,4,10,9,0,2,0,5,3] [] [] t125978 = true := by
  decide +kernel
def t125977 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125977_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,2,0,5,3] [11] [] t125977 = true := by
  decide +kernel
def t125976 : CertTree := (.conflictDup 1 3 8 10)
theorem t125976_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,2,11,5,3] [] [] t125976 = true := by
  decide +kernel
def t125975 : CertTree := (.conflictDup 1 4 5 7)
theorem t125975_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,11,2,0,5,3] [] [] t125975 = true := by
  decide +kernel
def t125974 : CertTree := (.conflictDup 1 4 4 6)
theorem t125974_ok : checkTreeNode 12 85 12 [1,6,10,4,11,9,0,2,0,5,3] [] [] t125974 = true := by
  decide +kernel
def t125973 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125973_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,2,0,5,3] [11] [] t125973 = true := by
  decide +kernel
def t125972 : CertTree := (.conflictDup 4 6 8 11)
theorem t125972_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,2,11,5,3] [] [] t125972 = true := by
  decide +kernel
def t125971 : CertTree := (.conflictDup 3 5 6 8)
theorem t125971_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,11,2,0,5,3] [] [] t125971 = true := by
  decide +kernel
def t125970 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t125970_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,0,2,0,5,3] [] [] t125970 = true := by
  decide +kernel
def t125969 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125969_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,2,0,5,3] [11] [] t125969 = true := by
  decide +kernel
def t125968 : CertTree := (.conflictDup 5 8 8 10)
theorem t125968_ok : checkTreeNode 12 85 12 [1,7,0,4,0,5,10,2,11,6,3] [] [] t125968 = true := by
  decide +kernel
def t125967 : CertTree := (.conflictDup 3 5 5 7)
theorem t125967_ok : checkTreeNode 12 85 12 [1,7,0,4,11,5,10,2,0,6,3] [] [] t125967 = true := by
  decide +kernel
def t125966 : CertTree := (.conflictDup 2 4 5 7)
theorem t125966_ok : checkTreeNode 12 85 12 [1,7,11,4,0,5,10,2,0,6,3] [] [] t125966 = true := by
  decide +kernel
def t125965 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125965_ok : checkTreeNode 12 85 12 [1,7,0,4,0,5,10,2,0,6,3] [11] [] t125965 = true := by
  decide +kernel
def t125964 : CertTree := (.conflictDup 3 6 7 10)
theorem t125964_ok : checkTreeNode 12 85 12 [1,7,0,4,10,5,0,2,11,6,3] [] [] t125964 = true := by
  decide +kernel
def t125963 : CertTree := (.dual 10002 [(521,p 0xb96940b49c5a4c34618830c2),(208,p 0x2e5a5034418820c2),(417,p 0x2e5a5024418818c2)] [])
theorem t125963_ok : checkTreeNode 12 85 12 [1,7,0,4,10,5,11,2,0,6,3] [] [] t125963 = true := by
  decide +kernel
def t125962 : CertTree := (.conflictDup 2 4 4 6)
theorem t125962_ok : checkTreeNode 12 85 12 [1,7,11,4,10,5,0,2,0,6,3] [] [] t125962 = true := by
  decide +kernel
def t125961 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125961_ok : checkTreeNode 12 85 12 [1,7,0,4,10,5,0,2,0,6,3] [11] [] t125961 = true := by
  decide +kernel
def t125960 : CertTree := (.conflictDup 1 3 8 10)
theorem t125960_ok : checkTreeNode 12 85 12 [1,7,10,4,0,5,0,2,11,6,3] [] [] t125960 = true := by
  decide +kernel
def t125959 : CertTree := (.conflictDup 0 3 5 8)
theorem t125959_ok : checkTreeNode 12 85 12 [1,7,10,4,0,5,11,2,0,6,3] [] [] t125959 = true := by
  decide +kernel
def t125958 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t125958_ok : checkTreeNode 12 85 12 [1,7,10,4,11,5,0,2,0,6,3] [] [] t125958 = true := by
  decide +kernel
def t125957 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125957_ok : checkTreeNode 12 85 12 [1,7,10,4,0,5,0,2,0,6,3] [11] [] t125957 = true := by
  decide +kernel
def t88998 : CertTree := (.advance 3 5 t125987)
theorem t88998_ok : checkTreeNode 12 85 11 [1,9,0,4,7,6,0,2,0,5,3] [] [] t88998 = true := by
  dsimp only [t88998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125987_ok]
  decide +kernel
def t88997 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88997_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,2,10,5,3] [] [] t88997 = true := by
  decide +kernel
def t88996 : CertTree := (.advance 6 8 t125986)
theorem t88996_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,9,2,0,5,3] [] [] t88996 = true := by
  dsimp only [t88996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125986_ok]
  decide +kernel
def t88995 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t88995_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,9,2,0,5,3] [] [] t88995 = true := by
  decide +kernel
def t88994 : CertTree := (.advance 6 8 t125985)
theorem t88994_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,9,2,0,5,3] [] [] t88994 = true := by
  dsimp only [t88994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125985_ok]
  decide +kernel
def t88993 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88993_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,2,0,5,3] [10] [] t88993 = true := by
  decide +kernel
def t88992 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t88992_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,2,10,5,3] [] [] t88992 = true := by
  decide +kernel
def t88991 : CertTree := (.branch false t125981 [(2,t125982),(4,t125983),(8,t125984)])
theorem t88991_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,10,2,0,5,3] [] [] t88991 = true := by
  dsimp only [t88991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125981_ok,t125982_ok,t125983_ok,t125984_ok]
  decide +kernel
def t88990 : CertTree := (.branch false t125977 [(2,t125978),(6,t125979),(8,t125980)])
theorem t88990_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,0,2,0,5,3] [] [] t88990 = true := by
  dsimp only [t88990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125977_ok,t125978_ok,t125979_ok,t125980_ok]
  decide +kernel
def t88989 : CertTree := (.branch false t125973 [(4,t125974),(6,t125975),(8,t125976)])
theorem t88989_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,0,2,0,5,3] [] [] t88989 = true := by
  dsimp only [t88989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125973_ok,t125974_ok,t125975_ok,t125976_ok]
  decide +kernel
def t88988 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88988_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,2,0,5,3] [10] [] t88988 = true := by
  decide +kernel
def t88987 : CertTree := (.dual 10002 [(1429,p 0x13446314318824418820c2),(1428,p 0x1134631418c6)] [])
theorem t88987_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,2,10,5,3] [] [] t88987 = true := by
  decide +kernel
def t88986 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t88986_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,10,2,0,5,3] [] [] t88986 = true := by
  decide +kernel
def t88985 : CertTree := (.branch false t125969 [(2,t125970),(6,t125971),(8,t125972)])
theorem t88985_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,0,2,0,5,3] [] [] t88985 = true := by
  dsimp only [t88985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125969_ok,t125970_ok,t125971_ok,t125972_ok]
  decide +kernel
def t88984 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88984_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,0,2,0,5,3] [] [] t88984 = true := by
  decide +kernel
def t88983 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88983_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,2,0,5,3] [10] [] t88983 = true := by
  decide +kernel
def t88982 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t88982_ok : checkTreeNode 12 85 11 [1,7,0,4,0,5,0,2,10,6,3] [] [] t88982 = true := by
  decide +kernel
def t88981 : CertTree := (.branch false t125965 [(2,t125966),(4,t125967),(8,t125968)])
theorem t88981_ok : checkTreeNode 12 85 11 [1,7,0,4,0,5,10,2,0,6,3] [] [] t88981 = true := by
  dsimp only [t88981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125965_ok,t125966_ok,t125967_ok,t125968_ok]
  decide +kernel
def t88980 : CertTree := (.branch false t125961 [(2,t125962),(6,t125963),(8,t125964)])
theorem t88980_ok : checkTreeNode 12 85 11 [1,7,0,4,10,5,0,2,0,6,3] [] [] t88980 = true := by
  dsimp only [t88980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125961_ok,t125962_ok,t125963_ok,t125964_ok]
  decide +kernel
def t88979 : CertTree := (.branch false t125957 [(4,t125958),(6,t125959),(8,t125960)])
theorem t88979_ok : checkTreeNode 12 85 11 [1,7,10,4,0,5,0,2,0,6,3] [] [] t88979 = true := by
  dsimp only [t88979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125957_ok,t125958_ok,t125959_ok,t125960_ok]
  decide +kernel
def t88978 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88978_ok : checkTreeNode 12 85 11 [1,7,0,4,0,5,0,2,0,6,3] [10] [] t88978 = true := by
  decide +kernel
def t88977 : CertTree := (.conflictDup 3 6 8 10)
theorem t88977_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,2,10,8,3] [] [] t88977 = true := by
  decide +kernel
def t88976 : CertTree := (.dual 10001 [(667,p 0xb96940b49c4a4c2c518828c2),(333,p 0xb96940b49c4a4c2c418820c2),(1667,p 0x18c6)] [])
theorem t88976_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,10,2,0,8,3] [] [] t88976 = true := by
  decide +kernel
def t88975 : CertTree := (.conflictDup 2 4 4 6)
theorem t88975_ok : checkTreeNode 12 85 11 [1,6,10,4,9,5,0,2,0,8,3] [] [] t88975 = true := by
  decide +kernel
def t88974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88974_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,2,0,8,3] [10] [] t88974 = true := by
  decide +kernel
def t52954 : CertTree := (.conflictDup 3 6 8 11)
theorem t52954_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,2,9,5,3] [] [] t52954 = true := by
  decide +kernel
def t52953 : CertTree := (.conflictDup 3 5 6 8)
theorem t52953_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,9,2,0,5,3] [] [] t52953 = true := by
  decide +kernel
def t52952 : CertTree := (.conflictDup 2 4 4 6)
theorem t52952_ok : checkTreeNode 12 85 10 [1,0,9,4,7,6,0,2,0,5,3] [] [] t52952 = true := by
  decide +kernel
def t52951 : CertTree := (.advance 0 2 t88998)
theorem t52951_ok : checkTreeNode 12 85 10 [1,9,0,4,7,6,0,2,0,5,3] [] [] t52951 = true := by
  dsimp only [t52951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88998_ok]
  decide +kernel
def t52950 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t52950_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,2,0,5,3] [9] [] t52950 = true := by
  decide +kernel
def t52949 : CertTree := (.dual 7 [(1,p 0x2e89a31482c418820c2)] [])
theorem t52949_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,2,9,5,3] [] [] t52949 = true := by
  decide +kernel
def t52948 : CertTree := (.branch false t88993 [(2,t88994),(4,t88995),(5,t88996),(8,t88997)])
theorem t52948_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,9,2,0,5,3] [] [] t52948 = true := by
  dsimp only [t52948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88993_ok,t88994_ok,t88995_ok,t88996_ok,t88997_ok]
  decide +kernel
def t52947 : CertTree := (.branch false t88988 [(2,t88989),(4,t88990),(6,t88991),(8,t88992)])
theorem t52947_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,0,2,0,5,3] [] [] t52947 = true := by
  dsimp only [t52947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88988_ok,t88989_ok,t88990_ok,t88991_ok,t88992_ok]
  decide +kernel
def t52946 : CertTree := (.branch false t88983 [(2,t88984),(5,t88985),(6,t88986),(8,t88987)])
theorem t52946_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,0,2,0,5,3] [] [] t52946 = true := by
  dsimp only [t52946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88983_ok,t88984_ok,t88985_ok,t88986_ok,t88987_ok]
  decide +kernel
def t52945 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t52945_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,0,2,0,5,3] [] [] t52945 = true := by
  decide +kernel
def t52944 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t52944_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,2,0,5,3] [9] [] t52944 = true := by
  decide +kernel
def t52943 : CertTree := (.branch false t88978 [(2,t88979),(4,t88980),(6,t88981),(8,t88982)])
theorem t52943_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,0,2,0,6,3] [] [] t52943 = true := by
  dsimp only [t52943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88978_ok,t88979_ok,t88980_ok,t88981_ok,t88982_ok]
  decide +kernel
def t52942 : CertTree := (.conflictDup 7 9 9 11)
theorem t52942_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,2,9,8,3] [] [] t52942 = true := by
  decide +kernel
def t52941 : CertTree := (.conflictDup 6 8 9 11)
theorem t52941_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,2,0,8,3] [] [] t52941 = true := by
  decide +kernel
def t52940 : CertTree := (.branch false t88974 [(2,t88975),(6,t88976),(8,t88977)])
theorem t52940_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,2,0,8,3] [] [] t52940 = true := by
  dsimp only [t52940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88974_ok,t88975_ok,t88976_ok,t88977_ok]
  decide +kernel
def t52939 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t52939_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,2,0,8,3] [] [] t52939 = true := by
  decide +kernel
def t52938 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52938_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,2,0,8,3] [9] [] t52938 = true := by
  decide +kernel
def t28047 : CertTree := (.branch false t52950 [(1,t52951),(2,t52952),(6,t52953),(8,t52954)])
theorem t28047_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,2,0,5,3] [] [] t28047 = true := by
  dsimp only [t28047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52950_ok,t52951_ok,t52952_ok,t52953_ok,t52954_ok]
  decide +kernel
def t28046 : CertTree := (.branch false t52944 [(2,t52945),(4,t52946),(5,t52947),(6,t52948),(8,t52949)])
theorem t28046_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,2,0,5,3] [] [] t28046 = true := by
  dsimp only [t28046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52944_ok,t52945_ok,t52946_ok,t52947_ok,t52948_ok,t52949_ok]
  decide +kernel
def t28045 : CertTree := (.advance 9 11 t52943)
theorem t28045_ok : checkTreeNode 12 85 9 [1,7,0,4,0,5,0,2,0,6,3] [] [] t28045 = true := by
  dsimp only [t28045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52943_ok]
  decide +kernel
def t28044 : CertTree := (.branch false t52938 [(2,t52939),(4,t52940),(6,t52941),(8,t52942)])
theorem t28044_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,2,0,8,3] [] [] t28044 = true := by
  dsimp only [t28044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52938_ok,t52939_ok,t52940_ok,t52941_ok,t52942_ok]
  decide +kernel
def t28043 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41320e61a314824418820c2),(555,p 0xa528294a)] [])
theorem t28043_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,2,8,0,3] [] [] t28043 = true := by
  decide +kernel
def t28042 : CertTree := (.dual 10002 [(667,p 0x175cb4a05a4e252622414834518828c2),(444,p 0xbae5a5025271a314824418820c2),(111,p 0x5d3252816294824418820c2),(1778,p 0x5294)] [])
theorem t28042_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,8,2,0,0,3] [] [] t28042 = true := by
  decide +kernel
def t28041 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28041_ok : checkTreeNode 12 85 9 [1,6,0,4,8,5,0,2,0,0,3] [] [] t28041 = true := by
  decide +kernel
def t28040 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t28040_ok : checkTreeNode 12 85 9 [1,6,8,4,0,5,0,2,0,0,3] [] [] t28040 = true := by
  decide +kernel
def t28039 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t28039_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,2,0,0,3] [8] [] t28039 = true := by
  decide +kernel
def t14149 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t14149_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,2,7,5,3] [] [] t14149 = true := by
  decide +kernel
def t14148 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t14148_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,7,2,0,5,3] [] [] t14148 = true := by
  decide +kernel
def t14147 : CertTree := (.advance 9 11 t28047)
theorem t14147_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,0,2,0,5,3] [] [] t14147 = true := by
  dsimp only [t14147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28047_ok]
  decide +kernel
def t14146 : CertTree := (.dual 10000 [(263,p 0xb9694172ce622414820a31a3082),(526,p 0xb96941320e61e314814a3122082),(527,p 0xb96941120e61a314814a3122082),(526,p 0x1ce70a1082)] [])
theorem t14146_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,0,2,0,5,3] [] [] t14146 = true := by
  decide +kernel
def t14145 : CertTree := (.conflictDup 0 2 9 11)
theorem t14145_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,0,2,0,5,3] [] [] t14145 = true := by
  decide +kernel
def t14144 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14144_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,2,0,5,3] [7] [] t14144 = true := by
  decide +kernel
def t14143 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t14143_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,2,7,5,3] [] [] t14143 = true := by
  decide +kernel
def t14142 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t14142_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,7,2,0,5,3] [] [] t14142 = true := by
  decide +kernel
def t14141 : CertTree := (.dual 9998 [(833,p 0xb96941724e610728839069a3082),(834,p 0x1325280a1082)] [])
theorem t14141_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,0,2,0,5,3] [] [] t14141 = true := by
  decide +kernel
def t14140 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t14140_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,0,2,0,5,3] [] [] t14140 = true := by
  decide +kernel
def t14139 : CertTree := (.conflictDup 0 2 9 11)
theorem t14139_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,0,2,0,5,3] [] [] t14139 = true := by
  decide +kernel
def t14138 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t14138_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,2,0,5,3] [7] [] t14138 = true := by
  decide +kernel
def t14137 : CertTree := (.advance 9 11 t28046)
theorem t14137_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,0,2,0,5,3] [] [] t14137 = true := by
  dsimp only [t14137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28046_ok]
  decide +kernel
def t14136 : CertTree := (.conflictDup 7 9 9 11)
theorem t14136_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,2,7,6,3] [] [] t14136 = true := by
  decide +kernel
def t14135 : CertTree := (.conflictDup 6 8 9 11)
theorem t14135_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,7,2,0,6,3] [] [] t14135 = true := by
  decide +kernel
def t14134 : CertTree := (.dual 10005 [(417,p 0xb9694172ce612728839069a3082),(625,p 0x5cb4a089073083946922082),(833,p 0x25290a1082),(208,p 0xa1082)] [])
theorem t14134_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,0,2,0,6,3] [] [] t14134 = true := by
  decide +kernel
def t14133 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t14133_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,0,2,0,6,3] [] [] t14133 = true := by
  decide +kernel
def t14132 : CertTree := (.advance 0 2 t28045)
theorem t14132_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,0,2,0,6,3] [] [] t14132 = true := by
  dsimp only [t14132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28045_ok]
  decide +kernel
def t14131 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14131_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,2,0,6,3] [7] [] t14131 = true := by
  decide +kernel
def t14130 : CertTree := (.branch false t28039 [(2,t28040),(4,t28041),(6,t28042),(8,t28043),(9,t28044)])
theorem t14130_ok : checkTreeNode 12 85 8 [1,6,0,4,0,5,0,2,0,0,3] [] [] t14130 = true := by
  dsimp only [t14130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28039_ok,t28040_ok,t28041_ok,t28042_ok,t28043_ok,t28044_ok]
  decide +kernel
def t6482 : CertTree := (.conflictDup 7 9 9 11)
theorem t6482_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,2,6,5,3] [] [] t6482 = true := by
  decide +kernel
def t6481 : CertTree := (.conflictDup 6 8 9 11)
theorem t6481_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,6,2,0,5,3] [] [] t6481 = true := by
  decide +kernel
def t6480 : CertTree := (.branch false t14144 [(1,t14145),(2,t14146),(4,t14147),(6,t14148),(8,t14149)])
theorem t6480_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,0,2,0,5,3] [] [] t6480 = true := by
  dsimp only [t6480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14144_ok,t14145_ok,t14146_ok,t14147_ok,t14148_ok,t14149_ok]
  decide +kernel
def t6479 : CertTree := (.branch false t14138 [(1,t14139),(2,t14140),(5,t14141),(6,t14142),(8,t14143)])
theorem t6479_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,2,0,5,3] [] [] t6479 = true := by
  dsimp only [t6479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14138_ok,t14139_ok,t14140_ok,t14141_ok,t14142_ok,t14143_ok]
  decide +kernel
def t6478 : CertTree := (.dual 10005 [(455,p 0x172d282e9a2414818a3162882),(909,p 0x172d282289a314814a3122082),(454,p 0x1118c60a1082)] [])
theorem t6478_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,2,0,5,3] [] [] t6478 = true := by
  decide +kernel
def t6477 : CertTree := (.advance 0 2 t14137)
theorem t6477_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,2,0,5,3] [] [] t6477 = true := by
  dsimp only [t6477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14137_ok]
  decide +kernel
def t6476 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6476_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,2,0,5,3] [6] [] t6476 = true := by
  decide +kernel
def t6475 : CertTree := (.branch false t14131 [(1,t14132),(2,t14133),(4,t14134),(6,t14135),(8,t14136)])
theorem t6475_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,2,0,6,3] [] [] t6475 = true := by
  dsimp only [t6475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14131_ok,t14132_ok,t14133_ok,t14134_ok,t14135_ok,t14136_ok]
  decide +kernel
def t6474 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6474_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,2,6,0,3] [] [] t6474 = true := by
  decide +kernel
def t6473 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t6473_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,6,2,0,0,3] [] [] t6473 = true := by
  decide +kernel
def t6472 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t6472_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,0,2,0,0,3] [] [] t6472 = true := by
  decide +kernel
def t6471 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6471_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,0,2,0,0,3] [] [] t6471 = true := by
  decide +kernel
def t6470 : CertTree := (.advance 0 2 t14130)
theorem t6470_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,0,2,0,0,3] [] [] t6470 = true := by
  dsimp only [t6470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14130_ok]
  decide +kernel
def t6469 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t6469_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,2,0,0,3] [6] [] t6469 = true := by
  decide +kernel
def t2440 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t2440_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,2,0,0,3] [5] [] t2440 = true := by
  decide +kernel
def t2439 : CertTree := (.branch false t6476 [(1,t6477),(2,t6478),(4,t6479),(5,t6480),(6,t6481),(8,t6482)])
theorem t2439_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,2,0,5,3] [] [] t2439 = true := by
  dsimp only [t2439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6476_ok,t6477_ok,t6478_ok,t6479_ok,t6480_ok,t6481_ok,t6482_ok]
  decide +kernel
def t2438 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t2438_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,2,5,0,3] [] [] t2438 = true := by
  decide +kernel
def t2437 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t2437_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,5,2,0,0,3] [] [] t2437 = true := by
  decide +kernel
def t2436 : CertTree := (.branch false t6469 [(1,t6470),(2,t6471),(4,t6472),(6,t6473),(8,t6474),(9,t6475)])
theorem t2436_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,0,2,0,0,3] [] [] t2436 = true := by
  dsimp only [t2436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6469_ok,t6470_ok,t6471_ok,t6472_ok,t6473_ok,t6474_ok,t6475_ok]
  decide +kernel
end Pure12L85
