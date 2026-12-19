import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228571 : CertTree := (.conflictDup 0 4 7 10)
theorem t228571_ok : checkTreeNode 11 72 17 [1,5,16,2,9,4,8,14,3,7] [] [] t228571 = true := by
  decide +kernel
def t228570 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228570_ok : checkTreeNode 11 72 17 [1,5,0,2,9,4,8,14,3,7] [16] [] t228570 = true := by
  decide +kernel
def t226001 : CertTree := (.branch false t228570 [(2,t228571)])
theorem t226001_ok : checkTreeNode 11 72 16 [1,5,0,2,9,4,8,14,3,7] [] [] t226001 = true := by
  dsimp only [t226001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228570_ok,t228571_ok]
  decide +kernel
def t220652 : CertTree := (.advance 3 6 t226001)
theorem t220652_ok : checkTreeNode 11 72 15 [1,5,0,2,9,4,8,14,3,7] [] [] t220652 = true := by
  dsimp only [t220652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226001_ok]
  decide +kernel
def t220651 : CertTree := (.conflictDup 1 4 4 7)
theorem t220651_ok : checkTreeNode 11 72 15 [1,5,14,2,9,4,8,0,3,7] [] [] t220651 = true := by
  decide +kernel
def t220650 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220650_ok : checkTreeNode 11 72 15 [1,5,0,2,9,4,8,0,3,7] [14] [] t220650 = true := by
  decide +kernel
def t208473 : CertTree := (.conflictDup 0 4 7 10)
theorem t208473_ok : checkTreeNode 11 72 14 [1,11,7,2,0,4,6,13,3,5] [] [] t208473 = true := by
  decide +kernel
def t208472 : CertTree := (.conflictDup 0 3 3 6)
theorem t208472_ok : checkTreeNode 11 72 14 [1,11,7,2,13,4,6,0,3,5] [] [] t208472 = true := by
  decide +kernel
def t208471 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208471_ok : checkTreeNode 11 72 14 [1,11,7,2,0,4,6,0,3,5] [13] [] t208471 = true := by
  decide +kernel
def t208470 : CertTree := (.conflictDup 0 3 7 9)
theorem t208470_ok : checkTreeNode 11 72 14 [1,10,5,2,0,4,8,13,3,6] [] [] t208470 = true := by
  decide +kernel
def t208469 : CertTree := (.conflictDup 1 4 4 6)
theorem t208469_ok : checkTreeNode 11 72 14 [1,10,5,2,13,4,8,0,3,6] [] [] t208469 = true := by
  decide +kernel
def t208468 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208468_ok : checkTreeNode 11 72 14 [1,10,5,2,0,4,8,0,3,6] [13] [] t208468 = true := by
  decide +kernel
def t208467 : CertTree := (.branch false t220650 [(2,t220651),(7,t220652)])
theorem t208467_ok : checkTreeNode 11 72 14 [1,5,0,2,9,4,8,0,3,7] [] [] t208467 = true := by
  dsimp only [t208467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220650_ok,t220651_ok,t220652_ok]
  decide +kernel
def t185459 : CertTree := (.branch false t208471 [(4,t208472),(7,t208473)])
theorem t185459_ok : checkTreeNode 11 72 13 [1,11,7,2,0,4,6,0,3,5] [] [] t185459 = true := by
  dsimp only [t185459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208471_ok,t208472_ok,t208473_ok]
  decide +kernel
def t185458 : CertTree := (.conflictDup 3 6 7 9)
theorem t185458_ok : checkTreeNode 11 72 13 [1,6,0,2,9,4,10,12,3,5] [] [] t185458 = true := by
  decide +kernel
def t185457 : CertTree := (.conflictDup 2 4 5 7)
theorem t185457_ok : checkTreeNode 11 72 13 [1,6,12,2,9,4,10,0,3,5] [] [] t185457 = true := by
  decide +kernel
def t185456 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185456_ok : checkTreeNode 11 72 13 [1,6,0,2,9,4,10,0,3,5] [12] [] t185456 = true := by
  decide +kernel
def t185455 : CertTree := (.conflictDup 1 3 7 9)
theorem t185455_ok : checkTreeNode 11 72 13 [1,6,9,2,0,4,10,12,3,5] [] [] t185455 = true := by
  decide +kernel
def t185454 : CertTree := (.conflictDup 3 5 5 7)
theorem t185454_ok : checkTreeNode 11 72 13 [1,6,9,2,12,4,10,0,3,5] [] [] t185454 = true := by
  decide +kernel
def t185453 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185453_ok : checkTreeNode 11 72 13 [1,6,9,2,0,4,10,0,3,5] [12] [] t185453 = true := by
  decide +kernel
def t185452 : CertTree := (.branch false t208468 [(4,t208469),(7,t208470)])
theorem t185452_ok : checkTreeNode 11 72 13 [1,10,5,2,0,4,8,0,3,6] [] [] t185452 = true := by
  dsimp only [t185452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208468_ok,t208469_ok,t208470_ok]
  decide +kernel
def t185451 : CertTree := (.conflictDup 3 6 7 10)
theorem t185451_ok : checkTreeNode 11 72 13 [1,5,0,2,12,4,9,8,3,7] [] [] t185451 = true := by
  decide +kernel
def t185450 : CertTree := (.conflictDup 0 3 7 10)
theorem t185450_ok : checkTreeNode 11 72 13 [1,5,12,2,0,4,9,8,3,7] [] [] t185450 = true := by
  decide +kernel
def t185449 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185449_ok : checkTreeNode 11 72 13 [1,5,0,2,0,4,9,8,3,7] [12] [] t185449 = true := by
  decide +kernel
def t185448 : CertTree := (.advance 4 6 t208467)
theorem t185448_ok : checkTreeNode 11 72 13 [1,5,0,2,9,4,8,0,3,7] [] [] t185448 = true := by
  dsimp only [t185448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208467_ok]
  decide +kernel
def t153694 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153694_ok : checkTreeNode 11 72 12 [1,0,7,2,0,4,6,11,3,5] [] [] t153694 = true := by
  decide +kernel
def t153693 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153693_ok : checkTreeNode 11 72 12 [1,0,7,2,11,4,6,0,3,5] [] [] t153693 = true := by
  decide +kernel
def t153692 : CertTree := (.advance 0 2 t185459)
theorem t153692_ok : checkTreeNode 11 72 12 [1,11,7,2,0,4,6,0,3,5] [] [] t153692 = true := by
  dsimp only [t153692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185459_ok]
  decide +kernel
def t153691 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153691_ok : checkTreeNode 11 72 12 [1,0,7,2,0,4,6,0,3,5] [11] [] t153691 = true := by
  decide +kernel
def t153690 : CertTree := (.conflictDup 3 6 7 10)
theorem t153690_ok : checkTreeNode 11 72 12 [1,6,0,2,11,4,10,9,3,5] [] [] t153690 = true := by
  decide +kernel
def t153689 : CertTree := (.conflictDup 1 3 7 10)
theorem t153689_ok : checkTreeNode 11 72 12 [1,6,11,2,0,4,10,9,3,5] [] [] t153689 = true := by
  decide +kernel
def t153688 : CertTree := (.dual 8 [(1,p 0x1a314824418820c2),(1,p 0x34629020c6)] [])
theorem t153688_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,10,9,3,5] [11] [] t153688 = true := by
  decide +kernel
def t153687 : CertTree := (.conflictDup 4 6 7 9)
theorem t153687_ok : checkTreeNode 11 72 12 [1,6,0,2,10,4,9,11,3,5] [] [] t153687 = true := by
  decide +kernel
def t153686 : CertTree := (.conflictDup 2 4 5 7)
theorem t153686_ok : checkTreeNode 11 72 12 [1,6,11,2,10,4,9,0,3,5] [] [] t153686 = true := by
  decide +kernel
def t153685 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t153685_ok : checkTreeNode 11 72 12 [1,6,0,2,10,4,9,0,3,5] [11] [] t153685 = true := by
  decide +kernel
def t153684 : CertTree := (.conflictDup 0 4 7 10)
theorem t153684_ok : checkTreeNode 11 72 12 [1,6,10,2,0,4,9,11,3,5] [] [] t153684 = true := by
  decide +kernel
def t153683 : CertTree := (.conflictDup 3 5 5 7)
theorem t153683_ok : checkTreeNode 11 72 12 [1,6,10,2,11,4,9,0,3,5] [] [] t153683 = true := by
  decide +kernel
def t153682 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t153682_ok : checkTreeNode 11 72 12 [1,6,10,2,0,4,9,0,3,5] [11] [] t153682 = true := by
  decide +kernel
def t153681 : CertTree := (.branch false t185456 [(2,t185457),(7,t185458)])
theorem t153681_ok : checkTreeNode 11 72 12 [1,6,0,2,9,4,10,0,3,5] [] [] t153681 = true := by
  dsimp only [t153681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185456_ok,t185457_ok,t185458_ok]
  decide +kernel
def t153680 : CertTree := (.branch false t185453 [(4,t185454),(7,t185455)])
theorem t153680_ok : checkTreeNode 11 72 12 [1,6,9,2,0,4,10,0,3,5] [] [] t153680 = true := by
  dsimp only [t153680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185453_ok,t185454_ok,t185455_ok]
  decide +kernel
def t153679 : CertTree := (.advance 5 7 t185452)
theorem t153679_ok : checkTreeNode 11 72 12 [1,10,5,2,0,4,8,0,3,6] [] [] t153679 = true := by
  dsimp only [t153679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185452_ok]
  decide +kernel
def t153678 : CertTree := (.branch false t185449 [(2,t185450),(4,t185451)])
theorem t153678_ok : checkTreeNode 11 72 12 [1,5,0,2,0,4,9,8,3,7] [] [] t153678 = true := by
  dsimp only [t153678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185449_ok,t185450_ok,t185451_ok]
  decide +kernel
def t153677 : CertTree := (.advance 5 7 t185448)
theorem t153677_ok : checkTreeNode 11 72 12 [1,5,0,2,9,4,8,0,3,7] [] [] t153677 = true := by
  dsimp only [t153677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185448_ok]
  decide +kernel
def t115925 : CertTree := (.branch false t153691 [(1,t153692),(4,t153693),(7,t153694)])
theorem t115925_ok : checkTreeNode 11 72 11 [1,0,7,2,0,4,6,0,3,5] [] [] t115925 = true := by
  dsimp only [t115925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153691_ok,t153692_ok,t153693_ok,t153694_ok]
  decide +kernel
def t115924 : CertTree := (.branch false t153688 [(2,t153689),(4,t153690)])
theorem t115924_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,10,9,3,5] [] [] t115924 = true := by
  dsimp only [t115924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153688_ok,t153689_ok,t153690_ok]
  decide +kernel
def t115923 : CertTree := (.conflictDup 3 5 7 9)
theorem t115923_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,0,9,3,5] [] [] t115923 = true := by
  decide +kernel
def t115922 : CertTree := (.conflictDup 0 3 7 10)
theorem t115922_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,0,9,3,5] [] [] t115922 = true := by
  decide +kernel
def t115921 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t115921_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,0,9,3,5] [10] [] t115921 = true := by
  decide +kernel
def t115920 : CertTree := (.conflictDup 5 7 7 9)
theorem t115920_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,9,10,3,5] [] [] t115920 = true := by
  decide +kernel
def t115919 : CertTree := (.branch false t153685 [(2,t153686),(7,t153687)])
theorem t115919_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,9,0,3,5] [] [] t115919 = true := by
  dsimp only [t115919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153685_ok,t153686_ok,t153687_ok]
  decide +kernel
def t115918 : CertTree := (.branch false t153682 [(4,t153683),(7,t153684)])
theorem t115918_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,9,0,3,5] [] [] t115918 = true := by
  dsimp only [t115918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153682_ok,t153683_ok,t153684_ok]
  decide +kernel
def t115917 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115917_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,9,0,3,5] [10] [] t115917 = true := by
  decide +kernel
def t115916 : CertTree := (.conflictDup 4 6 7 9)
theorem t115916_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,0,10,3,5] [] [] t115916 = true := by
  decide +kernel
def t115915 : CertTree := (.advance 3 5 t153681)
theorem t115915_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,10,0,3,5] [] [] t115915 = true := by
  dsimp only [t115915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153681_ok]
  decide +kernel
def t115914 : CertTree := (.dual 10001 [(1667,p 0xaa239cc),(3333,p 0x2239ce)] [])
theorem t115914_ok : checkTreeNode 11 72 11 [1,6,10,2,9,4,0,0,3,5] [] [] t115914 = true := by
  decide +kernel
def t115913 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t115913_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,0,0,3,5] [10] [] t115913 = true := by
  decide +kernel
def t115912 : CertTree := (.conflictDup 0 4 7 10)
theorem t115912_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,0,10,3,5] [] [] t115912 = true := by
  decide +kernel
def t115911 : CertTree := (.advance 2 4 t153680)
theorem t115911_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,10,0,3,5] [] [] t115911 = true := by
  dsimp only [t115911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153680_ok]
  decide +kernel
def t115910 : CertTree := (.conflictDup 0 3 3 6)
theorem t115910_ok : checkTreeNode 11 72 11 [1,6,9,2,10,4,0,0,3,5] [] [] t115910 = true := by
  decide +kernel
def t115909 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t115909_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,0,0,3,5] [10] [] t115909 = true := by
  decide +kernel
def t115908 : CertTree := (.dual 10001 [(435,p 0x1e39482c418820c2),(869,p 0x1a314824418820c2),(870,p 0x34629020c6)] [])
theorem t115908_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,10,5,3,9] [] [] t115908 = true := by
  decide +kernel
def t115907 : CertTree := (.conflictDup 3 5 8 10)
theorem t115907_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,0,5,3,9] [] [] t115907 = true := by
  decide +kernel
def t115906 : CertTree := (.conflictDup 2 4 8 10)
theorem t115906_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,0,5,3,9] [] [] t115906 = true := by
  decide +kernel
def t115905 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115905_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,0,5,3,9] [10] [] t115905 = true := by
  decide +kernel
def t115904 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t115904_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,8,10,3,6] [] [] t115904 = true := by
  decide +kernel
def t115903 : CertTree := (.conflictDup 3 5 5 7)
theorem t115903_ok : checkTreeNode 11 72 11 [1,0,5,2,10,4,8,0,3,6] [] [] t115903 = true := by
  decide +kernel
def t115902 : CertTree := (.advance 0 2 t153679)
theorem t115902_ok : checkTreeNode 11 72 11 [1,10,5,2,0,4,8,0,3,6] [] [] t115902 = true := by
  dsimp only [t115902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153679_ok]
  decide +kernel
def t115901 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115901_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,8,0,3,6] [10] [] t115901 = true := by
  decide +kernel
def t115900 : CertTree := (.advance 7 9 t153678)
theorem t115900_ok : checkTreeNode 11 72 11 [1,5,0,2,0,4,9,8,3,7] [] [] t115900 = true := by
  dsimp only [t115900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153678_ok]
  decide +kernel
def t115899 : CertTree := (.advance 3 5 t153677)
theorem t115899_ok : checkTreeNode 11 72 11 [1,5,0,2,9,4,8,0,3,7] [] [] t115899 = true := by
  dsimp only [t115899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153677_ok]
  decide +kernel
def t77476 : CertTree := (.advance 5 7 t115925)
theorem t77476_ok : checkTreeNode 11 72 10 [1,0,7,2,0,4,6,0,3,5] [] [] t77476 = true := by
  dsimp only [t77476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115925_ok]
  decide +kernel
def t77475 : CertTree := (.branch false t115921 [(2,t115922),(4,t115923),(6,t115924)])
theorem t77475_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,9,3,5] [] [] t77475 = true := by
  dsimp only [t77475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115921_ok,t115922_ok,t115923_ok,t115924_ok]
  decide +kernel
def t77474 : CertTree := (.branch false t115917 [(2,t115918),(4,t115919),(7,t115920)])
theorem t77474_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,9,0,3,5] [] [] t77474 = true := by
  dsimp only [t77474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115917_ok,t115918_ok,t115919_ok,t115920_ok]
  decide +kernel
def t77473 : CertTree := (.branch false t115913 [(2,t115914),(6,t115915),(7,t115916)])
theorem t77473_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,0,0,3,5] [] [] t77473 = true := by
  dsimp only [t77473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115913_ok,t115914_ok,t115915_ok,t115916_ok]
  decide +kernel
def t77472 : CertTree := (.branch false t115909 [(4,t115910),(6,t115911),(7,t115912)])
theorem t77472_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,0,0,3,5] [] [] t77472 = true := by
  dsimp only [t77472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115909_ok,t115910_ok,t115911_ok,t115912_ok]
  decide +kernel
def t77471 : CertTree := (.dual 10002 [(641,p 0x55528e622394834518828c2),(385,p 0x55520e61e31482c418820c2),(128,p 0x54f1ce61a31482c418820c2)] [])
theorem t77471_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,0,3,5] [9] [] t77471 = true := by
  decide +kernel
def t77470 : CertTree := (.branch false t115905 [(2,t115906),(4,t115907),(6,t115908)])
theorem t77470_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,5,3,9] [] [] t77470 = true := by
  dsimp only [t77470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115905_ok,t115906_ok,t115907_ok,t115908_ok]
  decide +kernel
def t77469 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t77469_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,9,5,3,0] [] [] t77469 = true := by
  decide +kernel
def t77468 : CertTree := (.dual 10001 [(526,p 0xa94a48a520a94730939449c834618830c2),(527,p 0x2a529229482641cc2c418820c2)] [])
theorem t77468_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,0,5,3,0] [] [] t77468 = true := by
  decide +kernel
def t77467 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t77467_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,0,5,3,0] [] [] t77467 = true := by
  decide +kernel
def t77466 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t77466_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,5,3,0] [9] [] t77466 = true := by
  decide +kernel
def t77465 : CertTree := (.branch false t115901 [(1,t115902),(4,t115903),(7,t115904)])
theorem t77465_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,8,0,3,6] [] [] t77465 = true := by
  dsimp only [t77465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115901_ok,t115902_ok,t115903_ok,t115904_ok]
  decide +kernel
def t77464 : CertTree := (.advance 8 10 t115900)
theorem t77464_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,8,3,7] [] [] t77464 = true := by
  dsimp only [t77464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115900_ok]
  decide +kernel
def t77463 : CertTree := (.conflictDup 3 5 7 9)
theorem t77463_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,8,3,7] [] [] t77463 = true := by
  decide +kernel
def t77462 : CertTree := (.conflictDup 2 4 7 9)
theorem t77462_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,8,3,7] [] [] t77462 = true := by
  decide +kernel
def t77461 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77461_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,8,3,7] [9] [] t77461 = true := by
  decide +kernel
def t77460 : CertTree := (.conflictDup 5 7 7 9)
theorem t77460_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,9,3,7] [] [] t77460 = true := by
  decide +kernel
def t77459 : CertTree := (.advance 8 10 t115899)
theorem t77459_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,8,0,3,7] [] [] t77459 = true := by
  dsimp only [t77459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115899_ok]
  decide +kernel
def t77458 : CertTree := (.dual 2 [(1,p 0x2508162948)] [])
theorem t77458_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,8,0,3,7] [] [] t77458 = true := by
  decide +kernel
def t77457 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77457_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,0,3,7] [9] [] t77457 = true := by
  decide +kernel
def t77456 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t77456_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,7,3,8] [] [] t77456 = true := by
  decide +kernel
def t77455 : CertTree := (.conflictDup 3 5 8 10)
theorem t77455_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,7,3,8] [] [] t77455 = true := by
  decide +kernel
def t77454 : CertTree := (.conflictDup 2 4 8 10)
theorem t77454_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,7,3,8] [] [] t77454 = true := by
  decide +kernel
def t77453 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77453_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,7,3,8] [9] [] t77453 = true := by
  decide +kernel
def t44341 : CertTree := (.advance 2 4 t77476)
theorem t44341_ok : checkTreeNode 11 72 9 [1,0,7,2,0,4,6,0,3,5] [] [] t44341 = true := by
  dsimp only [t44341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77476_ok]
  decide +kernel
def t44340 : CertTree := (.branch false t77471 [(2,t77472),(4,t77473),(6,t77474),(7,t77475)])
theorem t44340_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,0,3,5] [] [] t44340 = true := by
  dsimp only [t44340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77471_ok,t77472_ok,t77473_ok,t77474_ok,t77475_ok]
  decide +kernel
def t44339 : CertTree := (.branch false t77466 [(2,t77467),(4,t77468),(6,t77469),(9,t77470)])
theorem t44339_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,5,3,0] [] [] t44339 = true := by
  dsimp only [t44339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77466_ok,t77467_ok,t77468_ok,t77469_ok,t77470_ok]
  decide +kernel
def t44338 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t44338_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,8,3,6] [] [] t44338 = true := by
  decide +kernel
def t44337 : CertTree := (.advance 8 10 t77465)
theorem t44337_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,8,0,3,6] [] [] t44337 = true := by
  dsimp only [t44337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77465_ok]
  decide +kernel
def t44336 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t44336_ok : checkTreeNode 11 72 9 [1,0,5,2,8,4,0,0,3,6] [] [] t44336 = true := by
  decide +kernel
def t44335 : CertTree := (.conflictDup 0 2 8 10)
theorem t44335_ok : checkTreeNode 11 72 9 [1,8,5,2,0,4,0,0,3,6] [] [] t44335 = true := by
  decide +kernel
def t44334 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44334_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,0,3,6] [8] [] t44334 = true := by
  decide +kernel
def t44333 : CertTree := (.branch false t77461 [(2,t77462),(4,t77463),(6,t77464)])
theorem t44333_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,8,3,7] [] [] t44333 = true := by
  dsimp only [t44333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77461_ok,t77462_ok,t77463_ok,t77464_ok]
  decide +kernel
def t44332 : CertTree := (.branch false t77457 [(2,t77458),(4,t77459),(7,t77460)])
theorem t44332_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,0,3,7] [] [] t44332 = true := by
  dsimp only [t44332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77457_ok,t77458_ok,t77459_ok,t77460_ok]
  decide +kernel
def t44331 : CertTree := (.conflictDup 3 5 8 10)
theorem t44331_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,0,3,7] [] [] t44331 = true := by
  decide +kernel
def t44330 : CertTree := (.conflictDup 2 4 8 10)
theorem t44330_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,0,3,7] [] [] t44330 = true := by
  decide +kernel
def t44329 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44329_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,0,3,7] [8] [] t44329 = true := by
  decide +kernel
def t44328 : CertTree := (.branch false t77453 [(2,t77454),(4,t77455),(6,t77456)])
theorem t44328_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,7,3,8] [] [] t44328 = true := by
  dsimp only [t44328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77453_ok,t77454_ok,t77455_ok,t77456_ok]
  decide +kernel
def t44327 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44327_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,7,3,0] [] [] t44327 = true := by
  decide +kernel
def t44326 : CertTree := (.conflictDup 3 5 7 9)
theorem t44326_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,7,3,0] [] [] t44326 = true := by
  decide +kernel
def t44325 : CertTree := (.conflictDup 2 4 7 9)
theorem t44325_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,7,3,0] [] [] t44325 = true := by
  decide +kernel
def t44324 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44324_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,7,3,0] [8] [] t44324 = true := by
  decide +kernel
def t44323 : CertTree := (.conflictDup 5 7 8 10)
theorem t44323_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,0,3,8] [] [] t44323 = true := by
  decide +kernel
def t44322 : CertTree := (.conflictDup 5 7 7 9)
theorem t44322_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,8,3,0] [] [] t44322 = true := by
  decide +kernel
def t44321 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t44321_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,7,0,3,0] [] [] t44321 = true := by
  decide +kernel
def t44320 : CertTree := (.dual 3 [(1,p 0xa94a49321071a2948)] [])
theorem t44320_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,7,0,3,0] [] [] t44320 = true := by
  decide +kernel
def t44319 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44319_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,0,3,0] [8] [] t44319 = true := by
  decide +kernel
def t44318 : CertTree := (.conflictDup 4 6 8 10)
theorem t44318_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,0,3,8] [] [] t44318 = true := by
  decide +kernel
def t44317 : CertTree := (.conflictDup 4 6 7 9)
theorem t44317_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,8,3,0] [] [] t44317 = true := by
  decide +kernel
def t44316 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t44316_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,8,0,3,0] [] [] t44316 = true := by
  decide +kernel
def t44315 : CertTree := (.conflictDup 1 3 3 6)
theorem t44315_ok : checkTreeNode 11 72 9 [1,5,8,2,7,4,0,0,3,0] [] [] t44315 = true := by
  decide +kernel
def t44314 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t44314_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,0,3,0] [8] [] t44314 = true := by
  decide +kernel
def t21734 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21734_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,6,3,5] [] [] t21734 = true := by
  decide +kernel
def t21733 : CertTree := (.conflictDup 3 5 7 9)
theorem t21733_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,6,3,5] [] [] t21733 = true := by
  decide +kernel
def t21732 : CertTree := (.conflictDup 2 4 7 9)
theorem t21732_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,6,3,5] [] [] t21732 = true := by
  decide +kernel
def t21731 : CertTree := (.conflictDup 0 2 8 10)
theorem t21731_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,6,3,5] [] [] t21731 = true := by
  decide +kernel
def t21730 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21730_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,6,3,5] [7] [] t21730 = true := by
  decide +kernel
def t21729 : CertTree := (.conflictDup 5 7 7 9)
theorem t21729_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,7,3,5] [] [] t21729 = true := by
  decide +kernel
def t21728 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21728_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,6,0,3,5] [] [] t21728 = true := by
  decide +kernel
def t21727 : CertTree := (.advance 8 10 t44341)
theorem t21727_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,6,0,3,5] [] [] t21727 = true := by
  dsimp only [t21727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44341_ok]
  decide +kernel
def t21726 : CertTree := (.conflictDup 0 2 8 10)
theorem t21726_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,6,0,3,5] [] [] t21726 = true := by
  decide +kernel
def t21725 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t21725_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,0,3,5] [7] [] t21725 = true := by
  decide +kernel
def t21724 : CertTree := (.advance 8 10 t44340)
theorem t21724_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,0,0,3,5] [] [] t21724 = true := by
  dsimp only [t21724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44340_ok]
  decide +kernel
def t21723 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t21723_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,5,3,6] [] [] t21723 = true := by
  decide +kernel
def t21722 : CertTree := (.conflictDup 3 5 8 10)
theorem t21722_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,5,3,6] [] [] t21722 = true := by
  decide +kernel
def t21721 : CertTree := (.conflictDup 2 4 8 10)
theorem t21721_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,5,3,6] [] [] t21721 = true := by
  decide +kernel
def t21720 : CertTree := (.conflictDup 0 2 7 9)
theorem t21720_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,5,3,6] [] [] t21720 = true := by
  decide +kernel
def t21719 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21719_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,5,3,6] [7] [] t21719 = true := by
  decide +kernel
def t21718 : CertTree := (.advance 7 9 t44339)
theorem t21718_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,0,5,3,0] [] [] t21718 = true := by
  dsimp only [t21718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44339_ok]
  decide +kernel
def t21717 : CertTree := (.branch false t44334 [(1,t44335),(4,t44336),(6,t44337),(7,t44338)])
theorem t21717_ok : checkTreeNode 11 72 8 [1,0,5,2,0,4,0,0,3,6] [] [] t21717 = true := by
  dsimp only [t21717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44334_ok,t44335_ok,t44336_ok,t44337_ok,t44338_ok]
  decide +kernel
def t21716 : CertTree := (.branch false t44329 [(2,t44330),(4,t44331),(6,t44332),(7,t44333)])
theorem t21716_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,0,3,7] [] [] t21716 = true := by
  dsimp only [t21716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44329_ok,t44330_ok,t44331_ok,t44332_ok,t44333_ok]
  decide +kernel
def t21715 : CertTree := (.branch false t44324 [(2,t44325),(4,t44326),(6,t44327),(9,t44328)])
theorem t21715_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,7,3,0] [] [] t21715 = true := by
  dsimp only [t21715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44324_ok,t44325_ok,t44326_ok,t44327_ok,t44328_ok]
  decide +kernel
def t21714 : CertTree := (.branch false t44319 [(2,t44320),(4,t44321),(7,t44322),(9,t44323)])
theorem t21714_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,7,0,3,0] [] [] t21714 = true := by
  dsimp only [t21714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44319_ok,t44320_ok,t44321_ok,t44322_ok,t44323_ok]
  decide +kernel
def t21713 : CertTree := (.branch false t44314 [(2,t44315),(6,t44316),(7,t44317),(9,t44318)])
theorem t21713_ok : checkTreeNode 11 72 8 [1,5,0,2,7,4,0,0,3,0] [] [] t21713 = true := by
  dsimp only [t21713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44314_ok,t44315_ok,t44316_ok,t44317_ok,t44318_ok]
  decide +kernel
def t21712 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t21712_ok : checkTreeNode 11 72 8 [1,5,7,2,0,4,0,0,3,0] [] [] t21712 = true := by
  decide +kernel
def t21711 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21711_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,0,3,0] [7] [] t21711 = true := by
  decide +kernel
def t8173 : CertTree := (.branch false t21730 [(1,t21731),(2,t21732),(4,t21733),(6,t21734)])
theorem t8173_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,6,3,5] [] [] t8173 = true := by
  dsimp only [t8173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21730_ok,t21731_ok,t21732_ok,t21733_ok,t21734_ok]
  decide +kernel
def t8172 : CertTree := (.branch false t21725 [(1,t21726),(2,t21727),(4,t21728),(7,t21729)])
theorem t8172_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,0,3,5] [] [] t8172 = true := by
  dsimp only [t8172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21725_ok,t21726_ok,t21727_ok,t21728_ok,t21729_ok]
  decide +kernel
def t8171 : CertTree := (.conflictDup 3 5 8 10)
theorem t8171_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,0,3,5] [] [] t8171 = true := by
  decide +kernel
def t8170 : CertTree := (.conflictDup 2 4 8 10)
theorem t8170_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,0,3,5] [] [] t8170 = true := by
  decide +kernel
def t8169 : CertTree := (.advance 0 2 t21724)
theorem t8169_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,0,3,5] [] [] t8169 = true := by
  dsimp only [t8169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21724_ok]
  decide +kernel
def t8168 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t8168_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,0,3,5] [6] [] t8168 = true := by
  decide +kernel
def t8167 : CertTree := (.branch false t21719 [(1,t21720),(2,t21721),(4,t21722),(6,t21723)])
theorem t8167_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,5,3,6] [] [] t8167 = true := by
  dsimp only [t8167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21719_ok,t21720_ok,t21721_ok,t21722_ok,t21723_ok]
  decide +kernel
def t8166 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8166_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,5,3,0] [] [] t8166 = true := by
  decide +kernel
def t8165 : CertTree := (.conflictDup 3 5 7 9)
theorem t8165_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,5,3,0] [] [] t8165 = true := by
  decide +kernel
def t8164 : CertTree := (.conflictDup 2 4 7 9)
theorem t8164_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,5,3,0] [] [] t8164 = true := by
  decide +kernel
def t8163 : CertTree := (.advance 0 2 t21718)
theorem t8163_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,5,3,0] [] [] t8163 = true := by
  dsimp only [t8163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21718_ok]
  decide +kernel
def t8162 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8162_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,5,3,0] [6] [] t8162 = true := by
  decide +kernel
def t8161 : CertTree := (.conflictDup 5 7 8 10)
theorem t8161_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,0,3,6] [] [] t8161 = true := by
  decide +kernel
def t8160 : CertTree := (.conflictDup 5 7 7 9)
theorem t8160_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,6,3,0] [] [] t8160 = true := by
  decide +kernel
def t8159 : CertTree := (.dual 9998 [(690,p 0x1529492a520e25061082884106962882),(344,p 0x54a524a9483884185962882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8159_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,5,0,3,0] [] [] t8159 = true := by
  decide +kernel
def t8158 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8158_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,5,0,3,0] [] [] t8158 = true := by
  decide +kernel
def t8157 : CertTree := (.dual 10003 [(1429,p 0x1529492a4a0e25061e39482c418820c2),(5714,p 0x5294)] [])
theorem t8157_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,5,0,3,0] [] [] t8157 = true := by
  decide +kernel
def t8156 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8156_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,0,3,0] [6] [] t8156 = true := by
  decide +kernel
def t8155 : CertTree := (.advance 2 4 t21717)
theorem t8155_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,0,3,6] [] [] t8155 = true := by
  dsimp only [t8155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21717_ok]
  decide +kernel
def t8154 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t8154_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,6,3,0] [] [] t8154 = true := by
  decide +kernel
def t8153 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8153_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,6,0,3,0] [] [] t8153 = true := by
  decide +kernel
def t8152 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t8152_ok : checkTreeNode 11 72 7 [1,0,5,2,6,4,0,0,3,0] [] [] t8152 = true := by
  decide +kernel
def t8151 : CertTree := (.conflictDup 0 2 2 4)
theorem t8151_ok : checkTreeNode 11 72 7 [1,6,5,2,0,4,0,0,3,0] [] [] t8151 = true := by
  decide +kernel
def t8150 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8150_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,0,3,0] [6] [] t8150 = true := by
  decide +kernel
def t8149 : CertTree := (.branch false t21711 [(2,t21712),(4,t21713),(6,t21714),(7,t21715),(9,t21716)])
theorem t8149_ok : checkTreeNode 11 72 7 [1,5,0,2,0,4,0,0,3,0] [] [] t8149 = true := by
  dsimp only [t8149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21711_ok,t21712_ok,t21713_ok,t21714_ok,t21715_ok,t21716_ok]
  decide +kernel
def t2404 : CertTree := (.branch false t8168 [(1,t8169),(2,t8170),(4,t8171),(6,t8172),(7,t8173)])
theorem t2404_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,0,3,5] [] [] t2404 = true := by
  dsimp only [t2404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8168_ok,t8169_ok,t8170_ok,t8171_ok,t8172_ok,t8173_ok]
  decide +kernel
def t2403 : CertTree := (.branch false t8162 [(1,t8163),(2,t8164),(4,t8165),(6,t8166),(9,t8167)])
theorem t2403_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,5,3,0] [] [] t2403 = true := by
  dsimp only [t2403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8162_ok,t8163_ok,t8164_ok,t8165_ok,t8166_ok,t8167_ok]
  decide +kernel
def t2402 : CertTree := (.branch false t8156 [(1,t8157),(2,t8158),(4,t8159),(7,t8160),(9,t8161)])
theorem t2402_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,5,0,3,0] [] [] t2402 = true := by
  dsimp only [t2402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8156_ok,t8157_ok,t8158_ok,t8159_ok,t8160_ok,t8161_ok]
  decide +kernel
def t2401 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2401_ok : checkTreeNode 11 72 6 [1,0,0,2,5,4,0,0,3,0] [] [] t2401 = true := by
  decide +kernel
def t2400 : CertTree := (.branch false t8150 [(1,t8151),(4,t8152),(6,t8153),(7,t8154),(9,t8155)])
theorem t2400_ok : checkTreeNode 11 72 6 [1,0,5,2,0,4,0,0,3,0] [] [] t2400 = true := by
  dsimp only [t2400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8150_ok,t8151_ok,t8152_ok,t8153_ok,t8154_ok,t8155_ok]
  decide +kernel
def t2399 : CertTree := (.advance 0 2 t8149)
theorem t2399_ok : checkTreeNode 11 72 6 [1,5,0,2,0,4,0,0,3,0] [] [] t2399 = true := by
  dsimp only [t2399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8149_ok]
  decide +kernel
def t2398 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t2398_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,0,3,0] [5] [] t2398 = true := by
  decide +kernel
def t493 : CertTree := (.branch false t2398 [(1,t2399),(2,t2400),(4,t2401),(6,t2402),(7,t2403),(9,t2404)])
theorem t493_ok : checkTreeNode 11 72 5 [1,0,0,2,0,4,0,0,3,0] [] [] t493 = true := by
  dsimp only [t493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2398_ok,t2399_ok,t2400_ok,t2401_ok,t2402_ok,t2403_ok,t2404_ok]
  decide +kernel
end Pure11L72
