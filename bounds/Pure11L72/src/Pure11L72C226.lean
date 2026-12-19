import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229550 : CertTree := (.conflictDup 1 3 7 9)
theorem t229550_ok : checkTreeNode 11 72 17 [8,1,16,5,7,3,11,13,4,2] [] [] t229550 = true := by
  decide +kernel
def t229549 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229549_ok : checkTreeNode 11 72 17 [8,1,0,5,7,3,11,13,4,2] [16] [] t229549 = true := by
  decide +kernel
def t227883 : CertTree := (.conflictDup 2 5 7 10)
theorem t227883_ok : checkTreeNode 11 72 16 [7,1,4,15,6,10,3,14,9,2] [] [] t227883 = true := by
  decide +kernel
def t227882 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227882_ok : checkTreeNode 11 72 16 [7,1,4,0,6,10,3,14,9,2] [15] [] t227882 = true := by
  decide +kernel
def t227868 : CertTree := (.branch false t229549 [(2,t229550)])
theorem t227868_ok : checkTreeNode 11 72 16 [8,1,0,5,7,3,11,13,4,2] [] [] t227868 = true := by
  dsimp only [t227868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229549_ok,t229550_ok]
  decide +kernel
def t224673 : CertTree := (.branch false t227882 [(3,t227883)])
theorem t224673_ok : checkTreeNode 11 72 15 [7,1,4,0,6,10,3,14,9,2] [] [] t224673 = true := by
  dsimp only [t224673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227882_ok,t227883_ok]
  decide +kernel
def t224672 : CertTree := (.conflictDup 1 4 4 7)
theorem t224672_ok : checkTreeNode 11 72 15 [7,1,4,14,6,10,3,0,9,2] [] [] t224672 = true := by
  decide +kernel
def t224671 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224671_ok : checkTreeNode 11 72 15 [7,1,4,0,6,10,3,0,9,2] [14] [] t224671 = true := by
  decide +kernel
def t224655 : CertTree := (.advance 3 6 t227868)
theorem t224655_ok : checkTreeNode 11 72 15 [8,1,0,5,7,3,11,13,4,2] [] [] t224655 = true := by
  dsimp only [t224655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227868_ok]
  decide +kernel
def t224654 : CertTree := (.conflictDup 3 5 7 10)
theorem t224654_ok : checkTreeNode 11 72 15 [7,1,10,5,14,3,9,13,4,2] [] [] t224654 = true := by
  decide +kernel
def t224653 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t224653_ok : checkTreeNode 11 72 15 [7,1,10,5,0,3,9,13,4,2] [14] [] t224653 = true := by
  decide +kernel
def t217371 : CertTree := (.branch false t224671 [(3,t224672),(7,t224673)])
theorem t217371_ok : checkTreeNode 11 72 14 [7,1,4,0,6,10,3,0,9,2] [] [] t217371 = true := by
  dsimp only [t217371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224671_ok,t224672_ok,t224673_ok]
  decide +kernel
def t217318 : CertTree := (.conflictDup 1 4 7 10)
theorem t217318_ok : checkTreeNode 11 72 14 [9,1,11,7,0,3,5,13,4,2] [] [] t217318 = true := by
  decide +kernel
def t217317 : CertTree := (.conflictDup 0 3 4 7)
theorem t217317_ok : checkTreeNode 11 72 14 [9,1,11,7,13,3,5,0,4,2] [] [] t217317 = true := by
  decide +kernel
def t217316 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217316_ok : checkTreeNode 11 72 14 [9,1,11,7,0,3,5,0,4,2] [13] [] t217316 = true := by
  decide +kernel
def t217315 : CertTree := (.conflictDup 1 4 7 9)
theorem t217315_ok : checkTreeNode 11 72 14 [8,1,11,5,0,3,7,13,4,2] [] [] t217315 = true := by
  decide +kernel
def t217314 : CertTree := (.conflictDup 2 4 4 6)
theorem t217314_ok : checkTreeNode 11 72 14 [8,1,11,5,13,3,7,0,4,2] [] [] t217314 = true := by
  decide +kernel
def t217313 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217313_ok : checkTreeNode 11 72 14 [8,1,11,5,0,3,7,0,4,2] [13] [] t217313 = true := by
  decide +kernel
def t217312 : CertTree := (.advance 5 7 t224655)
theorem t217312_ok : checkTreeNode 11 72 14 [8,1,0,5,7,3,11,13,4,2] [] [] t217312 = true := by
  dsimp only [t217312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224655_ok]
  decide +kernel
def t217311 : CertTree := (.conflictDup 1 3 5 7)
theorem t217311_ok : checkTreeNode 11 72 14 [8,1,13,5,7,3,11,0,4,2] [] [] t217311 = true := by
  decide +kernel
def t217310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217310_ok : checkTreeNode 11 72 14 [8,1,0,5,7,3,11,0,4,2] [13] [] t217310 = true := by
  decide +kernel
def t217309 : CertTree := (.branch false t224653 [(4,t224654)])
theorem t217309_ok : checkTreeNode 11 72 14 [7,1,10,5,0,3,9,13,4,2] [] [] t217309 = true := by
  dsimp only [t217309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224653_ok,t224654_ok]
  decide +kernel
def t217308 : CertTree := (.conflictDup 1 4 4 6)
theorem t217308_ok : checkTreeNode 11 72 14 [7,1,10,5,13,3,9,0,4,2] [] [] t217308 = true := by
  decide +kernel
def t217307 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217307_ok : checkTreeNode 11 72 14 [7,1,10,5,0,3,9,0,4,2] [13] [] t217307 = true := by
  decide +kernel
def t202635 : CertTree := (.advance 5 7 t217371)
theorem t202635_ok : checkTreeNode 11 72 13 [7,1,4,0,6,10,3,0,9,2] [] [] t202635 = true := by
  dsimp only [t202635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217371_ok]
  decide +kernel
def t202511 : CertTree := (.branch false t217316 [(4,t217317),(7,t217318)])
theorem t202511_ok : checkTreeNode 11 72 13 [9,1,11,7,0,3,5,0,4,2] [] [] t202511 = true := by
  dsimp only [t202511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217316_ok,t217317_ok,t217318_ok]
  decide +kernel
def t202510 : CertTree := (.conflictDup 3 5 7 9)
theorem t202510_ok : checkTreeNode 11 72 13 [8,1,0,5,11,3,7,12,4,2] [] [] t202510 = true := by
  decide +kernel
def t202509 : CertTree := (.conflictDup 0 3 4 7)
theorem t202509_ok : checkTreeNode 11 72 13 [8,1,12,5,11,3,7,0,4,2] [] [] t202509 = true := by
  decide +kernel
def t202508 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202508_ok : checkTreeNode 11 72 13 [8,1,0,5,11,3,7,0,4,2] [12] [] t202508 = true := by
  decide +kernel
def t202507 : CertTree := (.branch false t217313 [(4,t217314),(7,t217315)])
theorem t202507_ok : checkTreeNode 11 72 13 [8,1,11,5,0,3,7,0,4,2] [] [] t202507 = true := by
  dsimp only [t202507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217313_ok,t217314_ok,t217315_ok]
  decide +kernel
def t202506 : CertTree := (.branch false t217310 [(2,t217311),(7,t217312)])
theorem t202506_ok : checkTreeNode 11 72 13 [8,1,0,5,7,3,11,0,4,2] [] [] t202506 = true := by
  dsimp only [t202506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217310_ok,t217311_ok,t217312_ok]
  decide +kernel
def t202505 : CertTree := (.branch false t217307 [(4,t217308),(7,t217309)])
theorem t202505_ok : checkTreeNode 11 72 13 [7,1,10,5,0,3,9,0,4,2] [] [] t202505 = true := by
  dsimp only [t202505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217307_ok,t217308_ok,t217309_ok]
  decide +kernel
def t176331 : CertTree := (.advance 0 3 t202635)
theorem t176331_ok : checkTreeNode 11 72 12 [7,1,4,0,6,10,3,0,9,2] [] [] t176331 = true := by
  dsimp only [t176331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202635_ok]
  decide +kernel
def t176169 : CertTree := (.dual 10 [(1,p 0x1e394824418820c2),(2,p 0x18a50e18c4)] [])
theorem t176169_ok : checkTreeNode 11 72 12 [9,1,0,7,0,3,5,11,4,2] [] [] t176169 = true := by
  decide +kernel
def t176168 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t176168_ok : checkTreeNode 11 72 12 [9,1,0,7,11,3,5,0,4,2] [] [] t176168 = true := by
  decide +kernel
def t176167 : CertTree := (.advance 1 3 t202511)
theorem t176167_ok : checkTreeNode 11 72 12 [9,1,11,7,0,3,5,0,4,2] [] [] t176167 = true := by
  dsimp only [t176167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202511_ok]
  decide +kernel
def t176166 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t176166_ok : checkTreeNode 11 72 12 [9,1,0,7,0,3,5,0,4,2] [11] [] t176166 = true := by
  decide +kernel
def t176165 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t176165_ok : checkTreeNode 11 72 12 [8,1,0,5,0,3,7,11,4,2] [] [] t176165 = true := by
  decide +kernel
def t176164 : CertTree := (.branch false t202508 [(2,t202509),(7,t202510)])
theorem t176164_ok : checkTreeNode 11 72 12 [8,1,0,5,11,3,7,0,4,2] [] [] t176164 = true := by
  dsimp only [t176164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202508_ok,t202509_ok,t202510_ok]
  decide +kernel
def t176163 : CertTree := (.advance 1 3 t202507)
theorem t176163_ok : checkTreeNode 11 72 12 [8,1,11,5,0,3,7,0,4,2] [] [] t176163 = true := by
  dsimp only [t176163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202507_ok]
  decide +kernel
def t176162 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t176162_ok : checkTreeNode 11 72 12 [8,1,0,5,0,3,7,0,4,2] [11] [] t176162 = true := by
  decide +kernel
def t176161 : CertTree := (.conflictDup 3 6 7 9)
theorem t176161_ok : checkTreeNode 11 72 12 [8,1,0,5,7,3,0,11,4,2] [] [] t176161 = true := by
  decide +kernel
def t176160 : CertTree := (.advance 3 5 t202506)
theorem t176160_ok : checkTreeNode 11 72 12 [8,1,0,5,7,3,11,0,4,2] [] [] t176160 = true := by
  dsimp only [t176160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202506_ok]
  decide +kernel
def t176159 : CertTree := (.conflictDup 1 3 3 5)
theorem t176159_ok : checkTreeNode 11 72 12 [8,1,11,5,7,3,0,0,4,2] [] [] t176159 = true := by
  decide +kernel
def t176158 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176158_ok : checkTreeNode 11 72 12 [8,1,0,5,7,3,0,0,4,2] [11] [] t176158 = true := by
  decide +kernel
def t176157 : CertTree := (.conflictDup 3 5 7 10)
theorem t176157_ok : checkTreeNode 11 72 12 [7,1,0,5,11,3,9,10,4,2] [] [] t176157 = true := by
  decide +kernel
def t176156 : CertTree := (.conflictDup 2 4 7 10)
theorem t176156_ok : checkTreeNode 11 72 12 [7,1,11,5,0,3,9,10,4,2] [] [] t176156 = true := by
  decide +kernel
def t176155 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176155_ok : checkTreeNode 11 72 12 [7,1,0,5,0,3,9,10,4,2] [11] [] t176155 = true := by
  decide +kernel
def t176154 : CertTree := (.conflictDup 3 5 7 9)
theorem t176154_ok : checkTreeNode 11 72 12 [7,1,0,5,10,3,9,11,4,2] [] [] t176154 = true := by
  decide +kernel
def t176153 : CertTree := (.conflictDup 1 3 5 7)
theorem t176153_ok : checkTreeNode 11 72 12 [7,1,11,5,10,3,9,0,4,2] [] [] t176153 = true := by
  decide +kernel
def t176152 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176152_ok : checkTreeNode 11 72 12 [7,1,0,5,10,3,9,0,4,2] [11] [] t176152 = true := by
  decide +kernel
def t176151 : CertTree := (.advance 5 7 t202505)
theorem t176151_ok : checkTreeNode 11 72 12 [7,1,10,5,0,3,9,0,4,2] [] [] t176151 = true := by
  dsimp only [t176151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202505_ok]
  decide +kernel
def t176150 : CertTree := (.conflictDup 3 6 7 10)
theorem t176150_ok : checkTreeNode 11 72 12 [7,1,0,5,9,3,10,11,4,2] [] [] t176150 = true := by
  decide +kernel
def t176149 : CertTree := (.conflictDup 1 3 4 6)
theorem t176149_ok : checkTreeNode 11 72 12 [7,1,11,5,9,3,10,0,4,2] [] [] t176149 = true := by
  decide +kernel
def t176148 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176148_ok : checkTreeNode 11 72 12 [7,1,0,5,9,3,10,0,4,2] [11] [] t176148 = true := by
  decide +kernel
def t176147 : CertTree := (.conflictDup 0 3 7 10)
theorem t176147_ok : checkTreeNode 11 72 12 [7,1,9,5,0,3,0,11,4,2] [] [] t176147 = true := by
  decide +kernel
def t176146 : CertTree := (.conflictDup 2 4 5 7)
theorem t176146_ok : checkTreeNode 11 72 12 [7,1,9,5,0,3,11,0,4,2] [] [] t176146 = true := by
  decide +kernel
def t176145 : CertTree := (.conflictDup 2 4 4 6)
theorem t176145_ok : checkTreeNode 11 72 12 [7,1,9,5,11,3,0,0,4,2] [] [] t176145 = true := by
  decide +kernel
def t176144 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t176144_ok : checkTreeNode 11 72 12 [7,1,9,5,0,3,0,0,4,2] [11] [] t176144 = true := by
  decide +kernel
def t141850 : CertTree := (.dual 10003 [(1429,p 0x44731458a41852082102),(2857,p 0x318c)] [])
theorem t141850_ok : checkTreeNode 11 72 11 [7,1,4,0,6,0,3,10,9,2] [] [] t141850 = true := by
  decide +kernel
def t141849 : CertTree := (.advance 8 10 t176331)
theorem t141849_ok : checkTreeNode 11 72 11 [7,1,4,0,6,10,3,0,9,2] [] [] t141849 = true := by
  dsimp only [t141849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176331_ok]
  decide +kernel
def t141848 : CertTree := (.dual 8 [(1,p 0x2a520e3c73143188),(2,p 0x8420318c)] [])
theorem t141848_ok : checkTreeNode 11 72 11 [7,1,4,10,6,0,3,0,9,2] [] [] t141848 = true := by
  decide +kernel
def t141847 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141847_ok : checkTreeNode 11 72 11 [7,1,4,0,6,0,3,0,9,2] [10] [] t141847 = true := by
  decide +kernel
def t141699 : CertTree := (.branch false t176166 [(2,t176167),(4,t176168),(7,t176169)])
theorem t141699_ok : checkTreeNode 11 72 11 [9,1,0,7,0,3,5,0,4,2] [] [] t141699 = true := by
  dsimp only [t141699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176166_ok,t176167_ok,t176168_ok,t176169_ok]
  decide +kernel
def t141698 : CertTree := (.conflictDup 5 7 7 10)
theorem t141698_ok : checkTreeNode 11 72 11 [8,1,0,5,0,3,10,7,4,2] [] [] t141698 = true := by
  decide +kernel
def t141697 : CertTree := (.conflictDup 4 6 7 10)
theorem t141697_ok : checkTreeNode 11 72 11 [8,1,0,5,10,3,0,7,4,2] [] [] t141697 = true := by
  decide +kernel
def t141696 : CertTree := (.conflictDup 1 3 7 9)
theorem t141696_ok : checkTreeNode 11 72 11 [8,1,10,5,0,3,0,7,4,2] [] [] t141696 = true := by
  decide +kernel
def t141695 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141695_ok : checkTreeNode 11 72 11 [8,1,0,5,0,3,0,7,4,2] [10] [] t141695 = true := by
  decide +kernel
def t141694 : CertTree := (.branch false t176162 [(2,t176163),(4,t176164),(7,t176165)])
theorem t141694_ok : checkTreeNode 11 72 11 [8,1,0,5,0,3,7,0,4,2] [] [] t141694 = true := by
  dsimp only [t141694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176162_ok,t176163_ok,t176164_ok,t176165_ok]
  decide +kernel
def t141693 : CertTree := (.branch false t176158 [(2,t176159),(6,t176160),(7,t176161)])
theorem t141693_ok : checkTreeNode 11 72 11 [8,1,0,5,7,3,0,0,4,2] [] [] t141693 = true := by
  dsimp only [t141693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176158_ok,t176159_ok,t176160_ok,t176161_ok]
  decide +kernel
def t141692 : CertTree := (.conflictDup 5 7 7 9)
theorem t141692_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,10,9,4,2] [] [] t141692 = true := by
  decide +kernel
def t141691 : CertTree := (.conflictDup 3 5 7 10)
theorem t141691_ok : checkTreeNode 11 72 11 [7,1,0,5,10,3,0,9,4,2] [] [] t141691 = true := by
  decide +kernel
def t141690 : CertTree := (.conflictDup 2 4 7 10)
theorem t141690_ok : checkTreeNode 11 72 11 [7,1,10,5,0,3,0,9,4,2] [] [] t141690 = true := by
  decide +kernel
def t141689 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141689_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,0,9,4,2] [10] [] t141689 = true := by
  decide +kernel
def t141688 : CertTree := (.branch false t176155 [(2,t176156),(4,t176157)])
theorem t141688_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,9,10,4,2] [] [] t141688 = true := by
  dsimp only [t141688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176155_ok,t176156_ok,t176157_ok]
  decide +kernel
def t141687 : CertTree := (.branch false t176152 [(2,t176153),(7,t176154)])
theorem t141687_ok : checkTreeNode 11 72 11 [7,1,0,5,10,3,9,0,4,2] [] [] t141687 = true := by
  dsimp only [t141687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176152_ok,t176153_ok,t176154_ok]
  decide +kernel
def t141686 : CertTree := (.advance 1 3 t176151)
theorem t141686_ok : checkTreeNode 11 72 11 [7,1,10,5,0,3,9,0,4,2] [] [] t141686 = true := by
  dsimp only [t141686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176151_ok]
  decide +kernel
def t141685 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141685_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,9,0,4,2] [10] [] t141685 = true := by
  decide +kernel
def t141684 : CertTree := (.conflictDup 3 5 7 9)
theorem t141684_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,0,10,4,2] [] [] t141684 = true := by
  decide +kernel
def t141683 : CertTree := (.branch false t176148 [(2,t176149),(7,t176150)])
theorem t141683_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,10,0,4,2] [] [] t141683 = true := by
  dsimp only [t141683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176148_ok,t176149_ok,t176150_ok]
  decide +kernel
def t141682 : CertTree := (.dual 5 [(1,p 0x1544739839ca),(1,p 0x2239ce)] [])
theorem t141682_ok : checkTreeNode 11 72 11 [7,1,10,5,9,3,0,0,4,2] [] [] t141682 = true := by
  decide +kernel
def t141681 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t141681_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,0,0,4,2] [10] [] t141681 = true := by
  decide +kernel
def t141680 : CertTree := (.branch false t176144 [(4,t176145),(6,t176146),(7,t176147)])
theorem t141680_ok : checkTreeNode 11 72 11 [7,1,9,5,0,3,0,0,4,2] [] [] t141680 = true := by
  dsimp only [t141680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176144_ok,t176145_ok,t176146_ok,t176147_ok]
  decide +kernel
def t102408 : CertTree := (.branch false t141847 [(3,t141848),(5,t141849),(7,t141850)])
theorem t102408_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,3,0,9,2] [] [] t102408 = true := by
  dsimp only [t102408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141847_ok,t141848_ok,t141849_ok,t141850_ok]
  decide +kernel
def t102407 : CertTree := (.conflictDup 0 3 6 8)
theorem t102407_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,3,9,0,2] [] [] t102407 = true := by
  decide +kernel
def t102406 : CertTree := (.conflictDup 0 3 5 7)
theorem t102406_ok : checkTreeNode 11 72 10 [7,1,4,0,6,9,3,0,0,2] [] [] t102406 = true := by
  decide +kernel
def t102405 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t102405_ok : checkTreeNode 11 72 10 [7,1,4,9,6,0,3,0,0,2] [] [] t102405 = true := by
  decide +kernel
def t102404 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102404_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,3,0,0,2] [9] [] t102404 = true := by
  decide +kernel
def t102403 : CertTree := (.conflictDup 0 3 8 10)
theorem t102403_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,3,0,9,2] [] [] t102403 = true := by
  decide +kernel
def t102402 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731458a41852082102),(1,p 0x1494873182108)] [])
theorem t102402_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,3,9,0,2] [] [] t102402 = true := by
  decide +kernel
def t102401 : CertTree := (.dual 10001 [(1667,p 0xaa2420e2c420c2104),(3333,p 0x1544841c2108)] [])
theorem t102401_ok : checkTreeNode 11 72 10 [6,1,4,0,8,9,3,0,0,2] [] [] t102401 = true := by
  decide +kernel
def t102400 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t102400_ok : checkTreeNode 11 72 10 [6,1,4,9,8,0,3,0,0,2] [] [] t102400 = true := by
  decide +kernel
def t102399 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102399_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,3,0,0,2] [9] [] t102399 = true := by
  decide +kernel
def t102292 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t102292_ok : checkTreeNode 11 72 10 [0,1,0,7,0,3,5,9,4,2] [] [] t102292 = true := by
  decide +kernel
def t102291 : CertTree := (.dual 10 [(1,p 0x15290714830841468a310b)] [])
theorem t102291_ok : checkTreeNode 11 72 10 [0,1,0,7,9,3,5,0,4,2] [] [] t102291 = true := by
  decide +kernel
def t102290 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a30a5109),(666,p 0x15290710830f1ca40a5189),(4667,p 0x3)] [])
theorem t102290_ok : checkTreeNode 11 72 10 [0,1,9,7,0,3,5,0,4,2] [] [] t102290 = true := by
  decide +kernel
def t102289 : CertTree := (.advance 0 2 t141699)
theorem t102289_ok : checkTreeNode 11 72 10 [9,1,0,7,0,3,5,0,4,2] [] [] t102289 = true := by
  dsimp only [t102289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141699_ok]
  decide +kernel
def t102288 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t102288_ok : checkTreeNode 11 72 10 [0,1,0,7,0,3,5,0,4,2] [9] [] t102288 = true := by
  decide +kernel
def t102287 : CertTree := (.branch false t141695 [(2,t141696),(4,t141697),(6,t141698)])
theorem t102287_ok : checkTreeNode 11 72 10 [8,1,0,5,0,3,0,7,4,2] [] [] t102287 = true := by
  dsimp only [t102287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141695_ok,t141696_ok,t141697_ok,t141698_ok]
  decide +kernel
def t102286 : CertTree := (.advance 5 7 t141694)
theorem t102286_ok : checkTreeNode 11 72 10 [8,1,0,5,0,3,7,0,4,2] [] [] t102286 = true := by
  dsimp only [t102286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141694_ok]
  decide +kernel
def t102285 : CertTree := (.advance 4 6 t141693)
theorem t102285_ok : checkTreeNode 11 72 10 [8,1,0,5,7,3,0,0,4,2] [] [] t102285 = true := by
  dsimp only [t102285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141693_ok]
  decide +kernel
def t102284 : CertTree := (.branch false t141689 [(2,t141690),(4,t141691),(6,t141692)])
theorem t102284_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,0,9,4,2] [] [] t102284 = true := by
  dsimp only [t102284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141689_ok,t141690_ok,t141691_ok,t141692_ok]
  decide +kernel
def t102283 : CertTree := (.branch false t141685 [(2,t141686),(4,t141687),(7,t141688)])
theorem t102283_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,9,0,4,2] [] [] t102283 = true := by
  dsimp only [t102283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141685_ok,t141686_ok,t141687_ok,t141688_ok]
  decide +kernel
def t102282 : CertTree := (.branch false t141681 [(2,t141682),(6,t141683),(7,t141684)])
theorem t102282_ok : checkTreeNode 11 72 10 [7,1,0,5,9,3,0,0,4,2] [] [] t102282 = true := by
  dsimp only [t102282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141681_ok,t141682_ok,t141683_ok,t141684_ok]
  decide +kernel
def t102281 : CertTree := (.advance 1 3 t141680)
theorem t102281_ok : checkTreeNode 11 72 10 [7,1,9,5,0,3,0,0,4,2] [] [] t102281 = true := by
  dsimp only [t102281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141680_ok]
  decide +kernel
def t102280 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102280_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,0,0,4,2] [9] [] t102280 = true := by
  decide +kernel
def t63287 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(2500,p 0xc6305)] [])
theorem t63287_ok : checkTreeNode 11 72 9 [0,1,4,0,6,0,3,8,7,2] [] [] t63287 = true := by
  decide +kernel
def t63286 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t63286_ok : checkTreeNode 11 72 9 [0,1,4,0,6,8,3,0,7,2] [] [] t63286 = true := by
  decide +kernel
def t63285 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63285_ok : checkTreeNode 11 72 9 [0,1,4,8,6,0,3,0,7,2] [] [] t63285 = true := by
  decide +kernel
def t63284 : CertTree := (.conflictDup 0 2 8 10)
theorem t63284_ok : checkTreeNode 11 72 9 [8,1,4,0,6,0,3,0,7,2] [] [] t63284 = true := by
  decide +kernel
def t63283 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t63283_ok : checkTreeNode 11 72 9 [0,1,4,0,6,0,3,0,7,2] [8] [] t63283 = true := by
  decide +kernel
def t63282 : CertTree := (.branch false t102404 [(3,t102405),(5,t102406),(7,t102407),(8,t102408)])
theorem t63282_ok : checkTreeNode 11 72 9 [7,1,4,0,6,0,3,0,0,2] [] [] t63282 = true := by
  dsimp only [t63282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102404_ok,t102405_ok,t102406_ok,t102407_ok,t102408_ok]
  decide +kernel
def t63281 : CertTree := (.dual 4 [(1,p 0x22420e3cb24420c2104),(1,p 0x44841c7962108)] [])
theorem t63281_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,3,0,8,2] [] [] t63281 = true := by
  decide +kernel
def t63280 : CertTree := (.conflictDup 0 3 6 8)
theorem t63280_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,3,8,0,2] [] [] t63280 = true := by
  decide +kernel
def t63279 : CertTree := (.conflictDup 0 3 5 7)
theorem t63279_ok : checkTreeNode 11 72 9 [6,1,4,0,0,8,3,0,0,2] [] [] t63279 = true := by
  decide +kernel
def t63278 : CertTree := (.branch false t102399 [(3,t102400),(5,t102401),(7,t102402),(8,t102403)])
theorem t63278_ok : checkTreeNode 11 72 9 [6,1,4,0,8,0,3,0,0,2] [] [] t63278 = true := by
  dsimp only [t63278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102399_ok,t102400_ok,t102401_ok,t102402_ok,t102403_ok]
  decide +kernel
def t63277 : CertTree := (.dual 2 [(1,p 0x55121071e294a)] [])
theorem t63277_ok : checkTreeNode 11 72 9 [6,1,4,8,0,0,3,0,0,2] [] [] t63277 = true := by
  decide +kernel
def t63276 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t63276_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,3,0,0,2] [8] [] t63276 = true := by
  decide +kernel
def t63193 : CertTree := (.conflictDup 5 7 7 10)
theorem t63193_ok : checkTreeNode 11 72 9 [0,1,0,7,0,3,8,5,4,2] [] [] t63193 = true := by
  decide +kernel
def t63192 : CertTree := (.conflictDup 4 6 7 10)
theorem t63192_ok : checkTreeNode 11 72 9 [0,1,0,7,8,3,0,5,4,2] [] [] t63192 = true := by
  decide +kernel
def t63191 : CertTree := (.conflictDup 1 3 7 9)
theorem t63191_ok : checkTreeNode 11 72 9 [0,1,8,7,0,3,0,5,4,2] [] [] t63191 = true := by
  decide +kernel
def t63190 : CertTree := (.conflictDup 0 2 7 9)
theorem t63190_ok : checkTreeNode 11 72 9 [8,1,0,7,0,3,0,5,4,2] [] [] t63190 = true := by
  decide +kernel
def t63189 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63189_ok : checkTreeNode 11 72 9 [0,1,0,7,0,3,0,5,4,2] [8] [] t63189 = true := by
  decide +kernel
def t63188 : CertTree := (.branch false t102288 [(0,t102289),(2,t102290),(4,t102291),(7,t102292)])
theorem t63188_ok : checkTreeNode 11 72 9 [0,1,0,7,0,3,5,0,4,2] [] [] t63188 = true := by
  dsimp only [t63188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102288_ok,t102289_ok,t102290_ok,t102291_ok,t102292_ok]
  decide +kernel
def t63187 : CertTree := (.conflictDup 5 7 7 9)
theorem t63187_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,8,7,4,2] [] [] t63187 = true := by
  decide +kernel
def t63186 : CertTree := (.conflictDup 3 5 7 10)
theorem t63186_ok : checkTreeNode 11 72 9 [0,1,0,5,8,3,0,7,4,2] [] [] t63186 = true := by
  decide +kernel
def t63185 : CertTree := (.conflictDup 2 4 7 10)
theorem t63185_ok : checkTreeNode 11 72 9 [0,1,8,5,0,3,0,7,4,2] [] [] t63185 = true := by
  decide +kernel
def t63184 : CertTree := (.advance 0 2 t102287)
theorem t63184_ok : checkTreeNode 11 72 9 [8,1,0,5,0,3,0,7,4,2] [] [] t63184 = true := by
  dsimp only [t63184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102287_ok]
  decide +kernel
def t63183 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63183_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,0,7,4,2] [8] [] t63183 = true := by
  decide +kernel
def t63182 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63182_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,7,8,4,2] [] [] t63182 = true := by
  decide +kernel
def t63181 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63181_ok : checkTreeNode 11 72 9 [0,1,0,5,8,3,7,0,4,2] [] [] t63181 = true := by
  decide +kernel
def t63180 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t63180_ok : checkTreeNode 11 72 9 [0,1,8,5,0,3,7,0,4,2] [] [] t63180 = true := by
  decide +kernel
def t63179 : CertTree := (.advance 0 2 t102286)
theorem t63179_ok : checkTreeNode 11 72 9 [8,1,0,5,0,3,7,0,4,2] [] [] t63179 = true := by
  dsimp only [t63179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102286_ok]
  decide +kernel
def t63178 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63178_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,7,0,4,2] [8] [] t63178 = true := by
  decide +kernel
def t63177 : CertTree := (.conflictDup 3 5 7 9)
theorem t63177_ok : checkTreeNode 11 72 9 [0,1,0,5,7,3,0,8,4,2] [] [] t63177 = true := by
  decide +kernel
def t63176 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63176_ok : checkTreeNode 11 72 9 [0,1,0,5,7,3,8,0,4,2] [] [] t63176 = true := by
  decide +kernel
def t63175 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63175_ok : checkTreeNode 11 72 9 [0,1,8,5,7,3,0,0,4,2] [] [] t63175 = true := by
  decide +kernel
def t63174 : CertTree := (.advance 0 2 t102285)
theorem t63174_ok : checkTreeNode 11 72 9 [8,1,0,5,7,3,0,0,4,2] [] [] t63174 = true := by
  dsimp only [t63174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102285_ok]
  decide +kernel
def t63173 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63173_ok : checkTreeNode 11 72 9 [0,1,0,5,7,3,0,0,4,2] [8] [] t63173 = true := by
  decide +kernel
def t63172 : CertTree := (.branch false t102280 [(2,t102281),(4,t102282),(6,t102283),(7,t102284)])
theorem t63172_ok : checkTreeNode 11 72 9 [7,1,0,5,0,3,0,0,4,2] [] [] t63172 = true := by
  dsimp only [t63172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102280_ok,t102281_ok,t102282_ok,t102283_ok,t102284_ok]
  decide +kernel
def t32303 : CertTree := (.dual 30 [(1,p 0x1544f18830a410b),(2,p 0x113cd1483084109),(2,p 0x1e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t32303_ok : checkTreeNode 11 72 8 [0,1,4,0,0,0,3,7,6,2] [] [] t32303 = true := by
  decide +kernel
def t32302 : CertTree := (.dual 10001 [(117,p 0x54a41c520c54f1c830e410b),(234,p 0x54a41c420c3cd1483084109),(994,p 0x54a41c420c3cb1083084107),(2749,p 0x5884205)] [])
theorem t32302_ok : checkTreeNode 11 72 8 [0,1,4,0,0,7,3,0,6,2] [] [] t32302 = true := by
  decide +kernel
def t32301 : CertTree := (.dual 10003 [(476,p 0x54a41c88e628d14830a4109),(476,p 0x54a41c88e628b14830a4109),(477,p 0x54a41c88e628b14830a4107),(2381,p 0xc6305)] [])
theorem t32301_ok : checkTreeNode 11 72 8 [0,1,4,0,7,0,3,0,6,2] [] [] t32301 = true := by
  decide +kernel
def t32300 : CertTree := (.dual 10001 [(882,p 0x54a41c99e314814a30a5109),(589,p 0x1525071e68a5209),(2058,p 0x68a5285)] [])
theorem t32300_ok : checkTreeNode 11 72 8 [0,1,4,7,0,0,3,0,6,2] [] [] t32300 = true := by
  decide +kernel
def t32299 : CertTree := (.conflictDup 0 2 8 10)
theorem t32299_ok : checkTreeNode 11 72 8 [7,1,4,0,0,0,3,0,6,2] [] [] t32299 = true := by
  decide +kernel
def t32298 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t32298_ok : checkTreeNode 11 72 8 [0,1,4,0,0,0,3,0,6,2] [7] [] t32298 = true := by
  decide +kernel
def t32297 : CertTree := (.branch false t63283 [(0,t63284),(3,t63285),(5,t63286),(7,t63287)])
theorem t32297_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,3,0,7,2] [] [] t32297 = true := by
  dsimp only [t32297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63283_ok,t63284_ok,t63285_ok,t63286_ok,t63287_ok]
  decide +kernel
def t32296 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t32296_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,3,7,0,2] [] [] t32296 = true := by
  decide +kernel
def t32295 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t32295_ok : checkTreeNode 11 72 8 [0,1,4,0,6,7,3,0,0,2] [] [] t32295 = true := by
  decide +kernel
def t32294 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t32294_ok : checkTreeNode 11 72 8 [0,1,4,7,6,0,3,0,0,2] [] [] t32294 = true := by
  decide +kernel
def t32293 : CertTree := (.advance 0 2 t63282)
theorem t32293_ok : checkTreeNode 11 72 8 [7,1,4,0,6,0,3,0,0,2] [] [] t32293 = true := by
  dsimp only [t32293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63282_ok]
  decide +kernel
def t32292 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t32292_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,3,0,0,2] [7] [] t32292 = true := by
  decide +kernel
def t32291 : CertTree := (.branch false t63276 [(3,t63277),(4,t63278),(5,t63279),(7,t63280),(8,t63281)])
theorem t32291_ok : checkTreeNode 11 72 8 [6,1,4,0,0,0,3,0,0,2] [] [] t32291 = true := by
  dsimp only [t32291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63276_ok,t63277_ok,t63278_ok,t63279_ok,t63280_ok,t63281_ok]
  decide +kernel
def t32259 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32259_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,7,5,4,2] [] [] t32259 = true := by
  decide +kernel
def t32258 : CertTree := (.dual 2 [(1,p 0xf1ce6163863105)] [])
theorem t32258_ok : checkTreeNode 11 72 8 [0,1,0,0,7,3,0,5,4,2] [] [] t32258 = true := by
  decide +kernel
def t32257 : CertTree := (.branch false t63189 [(0,t63190),(2,t63191),(4,t63192),(6,t63193)])
theorem t32257_ok : checkTreeNode 11 72 8 [0,1,0,7,0,3,0,5,4,2] [] [] t32257 = true := by
  dsimp only [t32257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63189_ok,t63190_ok,t63191_ok,t63192_ok,t63193_ok]
  decide +kernel
def t32256 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t32256_ok : checkTreeNode 11 72 8 [0,1,7,0,0,3,0,5,4,2] [] [] t32256 = true := by
  decide +kernel
def t32255 : CertTree := (.dual 2 [(1,p 0xf1ce61a48e18c4),(1,p 0x2108)] [])
theorem t32255_ok : checkTreeNode 11 72 8 [7,1,0,0,0,3,0,5,4,2] [] [] t32255 = true := by
  decide +kernel
def t32254 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t32254_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,0,5,4,2] [7] [] t32254 = true := by
  decide +kernel
def t32253 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32253_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,5,7,4,2] [] [] t32253 = true := by
  decide +kernel
def t32252 : CertTree := (.dual 10002 [(296,p 0x54a41c520c29051e78e310b),(355,p 0x54a41c520c29051e4883107),(2189,p 0x2108123863105),(1539,p 0x84205)] [])
theorem t32252_ok : checkTreeNode 11 72 8 [0,1,0,0,7,3,5,0,4,2] [] [] t32252 = true := by
  decide +kernel
def t32251 : CertTree := (.advance 5 7 t63188)
theorem t32251_ok : checkTreeNode 11 72 8 [0,1,0,7,0,3,5,0,4,2] [] [] t32251 = true := by
  dsimp only [t32251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63188_ok]
  decide +kernel
def t32250 : CertTree := (.conflictDup 1 3 5 7)
theorem t32250_ok : checkTreeNode 11 72 8 [0,1,7,0,0,3,5,0,4,2] [] [] t32250 = true := by
  decide +kernel
def t32249 : CertTree := (.conflictDup 0 2 5 7)
theorem t32249_ok : checkTreeNode 11 72 8 [7,1,0,0,0,3,5,0,4,2] [] [] t32249 = true := by
  decide +kernel
def t32248 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32248_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,5,0,4,2] [7] [] t32248 = true := by
  decide +kernel
def t32247 : CertTree := (.dual 2 [(1,p 0xf1ce6163863105)] [])
theorem t32247_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,0,7,4,2] [] [] t32247 = true := by
  decide +kernel
def t32246 : CertTree := (.dual 2 [(1,p 0x2508163863105)] [])
theorem t32246_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,7,0,4,2] [] [] t32246 = true := by
  decide +kernel
def t32245 : CertTree := (.dual 2 [(1,p 0x133c73983863105)] [])
theorem t32245_ok : checkTreeNode 11 72 8 [0,1,0,7,5,3,0,0,4,2] [] [] t32245 = true := by
  decide +kernel
def t32244 : CertTree := (.conflictDup 1 3 4 6)
theorem t32244_ok : checkTreeNode 11 72 8 [0,1,7,0,5,3,0,0,4,2] [] [] t32244 = true := by
  decide +kernel
def t32243 : CertTree := (.conflictDup 0 2 4 6)
theorem t32243_ok : checkTreeNode 11 72 8 [7,1,0,0,5,3,0,0,4,2] [] [] t32243 = true := by
  decide +kernel
def t32242 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t32242_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,0,0,4,2] [7] [] t32242 = true := by
  decide +kernel
def t32241 : CertTree := (.branch false t63183 [(0,t63184),(2,t63185),(4,t63186),(6,t63187)])
theorem t32241_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,0,7,4,2] [] [] t32241 = true := by
  dsimp only [t32241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63183_ok,t63184_ok,t63185_ok,t63186_ok,t63187_ok]
  decide +kernel
def t32240 : CertTree := (.branch false t63178 [(0,t63179),(2,t63180),(4,t63181),(7,t63182)])
theorem t32240_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,7,0,4,2] [] [] t32240 = true := by
  dsimp only [t32240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63178_ok,t63179_ok,t63180_ok,t63181_ok,t63182_ok]
  decide +kernel
def t32239 : CertTree := (.branch false t63173 [(0,t63174),(2,t63175),(6,t63176),(7,t63177)])
theorem t32239_ok : checkTreeNode 11 72 8 [0,1,0,5,7,3,0,0,4,2] [] [] t32239 = true := by
  dsimp only [t32239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63173_ok,t63174_ok,t63175_ok,t63176_ok,t63177_ok]
  decide +kernel
def t32238 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t32238_ok : checkTreeNode 11 72 8 [0,1,7,5,0,3,0,0,4,2] [] [] t32238 = true := by
  decide +kernel
def t32237 : CertTree := (.advance 0 2 t63172)
theorem t32237_ok : checkTreeNode 11 72 8 [7,1,0,5,0,3,0,0,4,2] [] [] t32237 = true := by
  dsimp only [t32237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63172_ok]
  decide +kernel
def t32236 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32236_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,0,0,4,2] [7] [] t32236 = true := by
  decide +kernel
def t13635 : CertTree := (.branch false t32298 [(0,t32299),(3,t32300),(4,t32301),(5,t32302),(7,t32303)])
theorem t13635_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,3,0,6,2] [] [] t13635 = true := by
  dsimp only [t13635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32298_ok,t32299_ok,t32300_ok,t32301_ok,t32302_ok,t32303_ok]
  decide +kernel
def t13634 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t13634_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,3,6,0,2] [] [] t13634 = true := by
  decide +kernel
def t13633 : CertTree := (.dual 9999 [(349,p 0x1554a41c520c44f1c830e410b),(441,p 0x1554941c420c3c91083084107),(644,p 0xaa2420e3491083084107),(643,p 0x1544841c6884207),(644,p 0x1544841c5884207),(569,p 0xa4a45884205)] [])
theorem t13633_ok : checkTreeNode 11 72 7 [0,1,4,0,0,6,3,0,0,2] [] [] t13633 = true := by
  decide +kernel
def t13632 : CertTree := (.branch false t32292 [(0,t32293),(3,t32294),(5,t32295),(7,t32296),(8,t32297)])
theorem t13632_ok : checkTreeNode 11 72 7 [0,1,4,0,6,0,3,0,0,2] [] [] t13632 = true := by
  dsimp only [t13632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32292_ok,t32293_ok,t32294_ok,t32295_ok,t32296_ok,t32297_ok]
  decide +kernel
def t13631 : CertTree := (.dual 10000 [(294,p 0x1554a41c8a2314818a30c510b),(588,p 0x1554941c89e294814a30a5109),(589,p 0x1554841c78c5287),(294,p 0x1544841c78c5287),(294,p 0x54842078c5287),(882,p 0x54842068a5287)] [])
theorem t13631_ok : checkTreeNode 11 72 7 [0,1,4,6,0,0,3,0,0,2] [] [] t13631 = true := by
  decide +kernel
def t13630 : CertTree := (.advance 0 2 t32291)
theorem t13630_ok : checkTreeNode 11 72 7 [6,1,4,0,0,0,3,0,0,2] [] [] t13630 = true := by
  dsimp only [t13630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32291_ok]
  decide +kernel
def t13629 : CertTree := (.dual 30 [(1,p 0x2aa94839544f18830a410b),(2,p 0x2aa9483913cd1483084109),(2,p 0x1529081e68a4207),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t13629_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,3,0,0,2] [6] [] t13629 = true := by
  decide +kernel
def t13621 : CertTree := (.branch false t32254 [(0,t32255),(2,t32256),(3,t32257),(4,t32258),(6,t32259)])
theorem t13621_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,0,5,4,2] [] [] t13621 = true := by
  dsimp only [t13621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32254_ok,t32255_ok,t32256_ok,t32257_ok,t32258_ok,t32259_ok]
  decide +kernel
def t13620 : CertTree := (.branch false t32248 [(0,t32249),(2,t32250),(3,t32251),(4,t32252),(7,t32253)])
theorem t13620_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,5,0,4,2] [] [] t13620 = true := by
  dsimp only [t13620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32248_ok,t32249_ok,t32250_ok,t32251_ok,t32252_ok,t32253_ok]
  decide +kernel
def t13619 : CertTree := (.branch false t32242 [(0,t32243),(2,t32244),(3,t32245),(6,t32246),(7,t32247)])
theorem t13619_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,0,4,2] [] [] t13619 = true := by
  dsimp only [t13619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32242_ok,t32243_ok,t32244_ok,t32245_ok,t32246_ok,t32247_ok]
  decide +kernel
def t13618 : CertTree := (.branch false t32236 [(0,t32237),(2,t32238),(4,t32239),(6,t32240),(7,t32241)])
theorem t13618_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,0,4,2] [] [] t13618 = true := by
  dsimp only [t13618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32236_ok,t32237_ok,t32238_ok,t32239_ok,t32240_ok,t32241_ok]
  decide +kernel
def t4443 : CertTree := (.branch false t13629 [(0,t13630),(3,t13631),(4,t13632),(5,t13633),(7,t13634),(8,t13635)])
theorem t4443_ok : checkTreeNode 11 72 6 [0,1,4,0,0,0,3,0,0,2] [] [] t4443 = true := by
  dsimp only [t4443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13629_ok,t13630_ok,t13631_ok,t13632_ok,t13633_ok,t13634_ok,t13635_ok]
  decide +kernel
def t4441 : CertTree := (.advance 8 10 t13621)
theorem t4441_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,5,4,2] [] [] t4441 = true := by
  dsimp only [t4441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13621_ok]
  decide +kernel
def t4440 : CertTree := (.advance 8 10 t13620)
theorem t4440_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,5,0,4,2] [] [] t4440 = true := by
  dsimp only [t4440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13620_ok]
  decide +kernel
def t4439 : CertTree := (.advance 8 10 t13619)
theorem t4439_ok : checkTreeNode 11 72 6 [0,1,0,0,5,3,0,0,4,2] [] [] t4439 = true := by
  dsimp only [t4439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13619_ok]
  decide +kernel
def t4438 : CertTree := (.advance 8 10 t13618)
theorem t4438_ok : checkTreeNode 11 72 6 [0,1,0,5,0,3,0,0,4,2] [] [] t4438 = true := by
  dsimp only [t4438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13618_ok]
  decide +kernel
def t4437 : CertTree := (.conflictDup 1 3 8 10)
theorem t4437_ok : checkTreeNode 11 72 6 [0,1,5,0,0,3,0,0,4,2] [] [] t4437 = true := by
  decide +kernel
def t4436 : CertTree := (.conflictDup 0 2 8 10)
theorem t4436_ok : checkTreeNode 11 72 6 [5,1,0,0,0,3,0,0,4,2] [] [] t4436 = true := by
  decide +kernel
def t4435 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t4435_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,0,4,2] [5] [] t4435 = true := by
  decide +kernel
def t1114 : CertTree := (.advance 1 3 t4443)
theorem t1114_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,3,0,0,2] [] [] t1114 = true := by
  dsimp only [t1114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4443_ok]
  decide +kernel
def t1112 : CertTree := (.dual 30 [(1,p 0x55529072a89e68a310b),(2,p 0x55529072279a5883109),(2,p 0x1529081e6963863107),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t1112_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,0,0,2] [4] [] t1112 = true := by
  decide +kernel
def t1111 : CertTree := (.branch false t4435 [(0,t4436),(2,t4437),(3,t4438),(4,t4439),(6,t4440),(7,t4441)])
theorem t1111_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,0,4,2] [] [] t1111 = true := by
  dsimp only [t1111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4435_ok,t4436_ok,t4437_ok,t4438_ok,t4439_ok,t4440_ok,t4441_ok]
  decide +kernel
end Pure11L72
