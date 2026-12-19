import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227484 : CertTree := (.conflictDup 2 5 7 10)
theorem t227484_ok : checkTreeNode 11 72 16 [2,1,10,7,12,4,5,15,8,6] [] [] t227484 = true := by
  decide +kernel
def t227483 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227483_ok : checkTreeNode 11 72 16 [2,1,10,7,12,4,5,0,8,6] [15] [] t227483 = true := by
  decide +kernel
def t223902 : CertTree := (.branch false t227483 [(7,t227484)])
theorem t223902_ok : checkTreeNode 11 72 15 [2,1,10,7,12,4,5,0,8,6] [] [] t223902 = true := by
  dsimp only [t223902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227483_ok,t227484_ok]
  decide +kernel
def t215402 : CertTree := (.advance 8 10 t223902)
theorem t215402_ok : checkTreeNode 11 72 14 [2,1,10,7,12,4,5,0,8,6] [] [] t215402 = true := by
  dsimp only [t215402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223902_ok]
  decide +kernel
def t197985 : CertTree := (.conflictDup 3 6 6 9)
theorem t197985_ok : checkTreeNode 11 72 13 [2,1,0,12,7,4,5,10,8,6] [] [] t197985 = true := by
  decide +kernel
def t197984 : CertTree := (.conflictDup 0 3 6 8)
theorem t197984_ok : checkTreeNode 11 72 13 [2,1,12,0,7,4,5,10,8,6] [] [] t197984 = true := by
  decide +kernel
def t197983 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197983_ok : checkTreeNode 11 72 13 [2,1,0,0,7,4,5,10,8,6] [12] [] t197983 = true := by
  decide +kernel
def t197982 : CertTree := (.conflictDup 3 7 7 10)
theorem t197982_ok : checkTreeNode 11 72 13 [2,1,0,10,7,4,5,12,8,6] [] [] t197982 = true := by
  decide +kernel
def t197981 : CertTree := (.dual 4 [(1,p 0x22420e),(2,p 0x4210)] [])
theorem t197981_ok : checkTreeNode 11 72 13 [2,1,12,10,7,4,5,0,8,6] [] [] t197981 = true := by
  decide +kernel
def t197980 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197980_ok : checkTreeNode 11 72 13 [2,1,0,10,7,4,5,0,8,6] [12] [] t197980 = true := by
  decide +kernel
def t197979 : CertTree := (.conflictDup 0 4 7 9)
theorem t197979_ok : checkTreeNode 11 72 13 [2,1,10,7,0,4,5,12,8,6] [] [] t197979 = true := by
  decide +kernel
def t197978 : CertTree := (.advance 0 3 t215402)
theorem t197978_ok : checkTreeNode 11 72 13 [2,1,10,7,12,4,5,0,8,6] [] [] t197978 = true := by
  dsimp only [t197978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215402_ok]
  decide +kernel
def t197977 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197977_ok : checkTreeNode 11 72 13 [2,1,10,7,0,4,5,0,8,6] [12] [] t197977 = true := by
  decide +kernel
def t197976 : CertTree := (.conflictDup 3 7 7 10)
theorem t197976_ok : checkTreeNode 11 72 13 [2,1,0,10,7,4,5,12,6,8] [] [] t197976 = true := by
  decide +kernel
def t197975 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t197975_ok : checkTreeNode 11 72 13 [2,1,12,10,7,4,5,0,6,8] [] [] t197975 = true := by
  decide +kernel
def t197974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197974_ok : checkTreeNode 11 72 13 [2,1,0,10,7,4,5,0,6,8] [12] [] t197974 = true := by
  decide +kernel
def t170059 : CertTree := (.conflictDup 3 5 7 9)
theorem t170059_ok : checkTreeNode 11 72 12 [2,1,0,10,8,4,5,11,7,6] [] [] t170059 = true := by
  decide +kernel
def t170058 : CertTree := (.conflictDup 1 3 4 6)
theorem t170058_ok : checkTreeNode 11 72 12 [2,1,11,10,8,4,5,0,7,6] [] [] t170058 = true := by
  decide +kernel
def t170057 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170057_ok : checkTreeNode 11 72 12 [2,1,0,10,8,4,5,0,7,6] [11] [] t170057 = true := by
  decide +kernel
def t170056 : CertTree := (.conflictDup 3 6 7 10)
theorem t170056_ok : checkTreeNode 11 72 12 [2,1,0,8,11,4,5,10,7,6] [] [] t170056 = true := by
  decide +kernel
def t170055 : CertTree := (.conflictDup 0 4 6 9)
theorem t170055_ok : checkTreeNode 11 72 12 [2,1,11,8,0,4,5,10,7,6] [] [] t170055 = true := by
  decide +kernel
def t170054 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170054_ok : checkTreeNode 11 72 12 [2,1,0,8,0,4,5,10,7,6] [11] [] t170054 = true := by
  decide +kernel
def t170053 : CertTree := (.conflictDup 3 5 7 9)
theorem t170053_ok : checkTreeNode 11 72 12 [2,1,0,8,10,4,5,11,7,6] [] [] t170053 = true := by
  decide +kernel
def t170052 : CertTree := (.conflictDup 2 4 4 7)
theorem t170052_ok : checkTreeNode 11 72 12 [2,1,11,8,10,4,5,0,7,6] [] [] t170052 = true := by
  decide +kernel
def t170051 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170051_ok : checkTreeNode 11 72 12 [2,1,0,8,10,4,5,0,7,6] [11] [] t170051 = true := by
  decide +kernel
def t170050 : CertTree := (.branch false t197983 [(2,t197984),(3,t197985)])
theorem t170050_ok : checkTreeNode 11 72 12 [2,1,0,0,7,4,5,10,8,6] [] [] t170050 = true := by
  dsimp only [t170050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197983_ok,t197984_ok,t197985_ok]
  decide +kernel
def t170049 : CertTree := (.branch false t197980 [(2,t197981),(7,t197982)])
theorem t170049_ok : checkTreeNode 11 72 12 [2,1,0,10,7,4,5,0,8,6] [] [] t170049 = true := by
  dsimp only [t170049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197980_ok,t197981_ok,t197982_ok]
  decide +kernel
def t170048 : CertTree := (.conflictDup 3 5 7 9)
theorem t170048_ok : checkTreeNode 11 72 12 [2,1,0,7,11,4,5,10,8,6] [] [] t170048 = true := by
  decide +kernel
def t170047 : CertTree := (.conflictDup 0 3 8 10)
theorem t170047_ok : checkTreeNode 11 72 12 [2,1,11,7,0,4,5,10,8,6] [] [] t170047 = true := by
  decide +kernel
def t170046 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170046_ok : checkTreeNode 11 72 12 [2,1,0,7,0,4,5,10,8,6] [11] [] t170046 = true := by
  decide +kernel
def t170045 : CertTree := (.branch false t197977 [(4,t197978),(7,t197979)])
theorem t170045_ok : checkTreeNode 11 72 12 [2,1,10,7,0,4,5,0,8,6] [] [] t170045 = true := by
  dsimp only [t170045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197977_ok,t197978_ok,t197979_ok]
  decide +kernel
def t170044 : CertTree := (.conflictDup 3 5 7 9)
theorem t170044_ok : checkTreeNode 11 72 12 [2,1,0,7,11,4,5,8,10,6] [] [] t170044 = true := by
  decide +kernel
def t170043 : CertTree := (.conflictDup 2 4 7 9)
theorem t170043_ok : checkTreeNode 11 72 12 [2,1,11,7,0,4,5,8,10,6] [] [] t170043 = true := by
  decide +kernel
def t170042 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170042_ok : checkTreeNode 11 72 12 [2,1,0,7,0,4,5,8,10,6] [11] [] t170042 = true := by
  decide +kernel
def t170041 : CertTree := (.conflictDup 6 8 8 10)
theorem t170041_ok : checkTreeNode 11 72 12 [2,1,0,7,8,4,5,11,10,6] [] [] t170041 = true := by
  decide +kernel
def t170040 : CertTree := (.conflictDup 1 3 4 6)
theorem t170040_ok : checkTreeNode 11 72 12 [2,1,11,7,8,4,5,0,10,6] [] [] t170040 = true := by
  decide +kernel
def t170039 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170039_ok : checkTreeNode 11 72 12 [2,1,0,7,8,4,5,0,10,6] [11] [] t170039 = true := by
  decide +kernel
def t170038 : CertTree := (.conflictDup 4 7 7 9)
theorem t170038_ok : checkTreeNode 11 72 12 [2,1,0,10,8,4,5,11,6,7] [] [] t170038 = true := by
  decide +kernel
def t170037 : CertTree := (.conflictDup 1 3 4 6)
theorem t170037_ok : checkTreeNode 11 72 12 [2,1,11,10,8,4,5,0,6,7] [] [] t170037 = true := by
  decide +kernel
def t170036 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170036_ok : checkTreeNode 11 72 12 [2,1,0,10,8,4,5,0,6,7] [11] [] t170036 = true := by
  decide +kernel
def t170035 : CertTree := (.conflictDup 3 6 7 10)
theorem t170035_ok : checkTreeNode 11 72 12 [2,1,0,8,11,4,5,10,6,7] [] [] t170035 = true := by
  decide +kernel
def t170034 : CertTree := (.conflictDup 2 4 5 8)
theorem t170034_ok : checkTreeNode 11 72 12 [2,1,11,8,0,4,5,10,6,7] [] [] t170034 = true := by
  decide +kernel
def t170033 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170033_ok : checkTreeNode 11 72 12 [2,1,0,8,0,4,5,10,6,7] [11] [] t170033 = true := by
  decide +kernel
def t170032 : CertTree := (.conflictDup 3 6 6 9)
theorem t170032_ok : checkTreeNode 11 72 12 [2,1,0,8,10,4,5,11,6,7] [] [] t170032 = true := by
  decide +kernel
def t170031 : CertTree := (.conflictDup 2 4 4 7)
theorem t170031_ok : checkTreeNode 11 72 12 [2,1,11,8,10,4,5,0,6,7] [] [] t170031 = true := by
  decide +kernel
def t170030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170030_ok : checkTreeNode 11 72 12 [2,1,0,8,10,4,5,0,6,7] [11] [] t170030 = true := by
  decide +kernel
def t170029 : CertTree := (.branch false t197974 [(2,t197975),(7,t197976)])
theorem t170029_ok : checkTreeNode 11 72 12 [2,1,0,10,7,4,5,0,6,8] [] [] t170029 = true := by
  dsimp only [t170029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197974_ok,t197975_ok,t197976_ok]
  decide +kernel
def t170028 : CertTree := (.conflictDup 4 7 7 9)
theorem t170028_ok : checkTreeNode 11 72 12 [2,1,0,6,10,4,5,11,8,7] [] [] t170028 = true := by
  decide +kernel
def t170027 : CertTree := (.conflictDup 0 3 4 6)
theorem t170027_ok : checkTreeNode 11 72 12 [2,1,11,6,10,4,5,0,8,7] [] [] t170027 = true := by
  decide +kernel
def t170026 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170026_ok : checkTreeNode 11 72 12 [2,1,0,6,10,4,5,0,8,7] [11] [] t170026 = true := by
  decide +kernel
def t133638 : CertTree := (.conflictDup 4 7 7 9)
theorem t133638_ok : checkTreeNode 11 72 11 [2,1,0,0,8,4,5,10,7,6] [] [] t133638 = true := by
  decide +kernel
def t133637 : CertTree := (.branch false t170057 [(2,t170058),(7,t170059)])
theorem t133637_ok : checkTreeNode 11 72 11 [2,1,0,10,8,4,5,0,7,6] [] [] t133637 = true := by
  dsimp only [t133637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170057_ok,t170058_ok,t170059_ok]
  decide +kernel
def t133636 : CertTree := (.conflictDup 0 3 8 10)
theorem t133636_ok : checkTreeNode 11 72 11 [2,1,10,0,8,4,5,0,7,6] [] [] t133636 = true := by
  decide +kernel
def t133635 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133635_ok : checkTreeNode 11 72 11 [2,1,0,0,8,4,5,0,7,6] [10] [] t133635 = true := by
  decide +kernel
def t133634 : CertTree := (.branch false t170054 [(2,t170055),(4,t170056)])
theorem t133634_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,10,7,6] [] [] t133634 = true := by
  dsimp only [t133634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170054_ok,t170055_ok,t170056_ok]
  decide +kernel
def t133633 : CertTree := (.branch false t170051 [(2,t170052),(7,t170053)])
theorem t133633_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,5,0,7,6] [] [] t133633 = true := by
  dsimp only [t133633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170051_ok,t170052_ok,t170053_ok]
  decide +kernel
def t133632 : CertTree := (.conflictDup 0 3 8 10)
theorem t133632_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,5,0,7,6] [] [] t133632 = true := by
  decide +kernel
def t133631 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133631_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,0,7,6] [10] [] t133631 = true := by
  decide +kernel
def t133630 : CertTree := (.conflictDup 5 8 8 10)
theorem t133630_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,7,10,6] [] [] t133630 = true := by
  decide +kernel
def t133629 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t133629_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,5,7,0,6] [] [] t133629 = true := by
  decide +kernel
def t133628 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t133628_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,5,7,0,6] [] [] t133628 = true := by
  decide +kernel
def t133627 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133627_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,7,0,6] [10] [] t133627 = true := by
  decide +kernel
def t133626 : CertTree := (.advance 4 6 t170050)
theorem t133626_ok : checkTreeNode 11 72 11 [2,1,0,0,7,4,5,10,8,6] [] [] t133626 = true := by
  dsimp only [t133626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170050_ok]
  decide +kernel
def t133625 : CertTree := (.advance 4 6 t170049)
theorem t133625_ok : checkTreeNode 11 72 11 [2,1,0,10,7,4,5,0,8,6] [] [] t133625 = true := by
  dsimp only [t133625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170049_ok]
  decide +kernel
def t133624 : CertTree := (.conflictDup 1 3 4 6)
theorem t133624_ok : checkTreeNode 11 72 11 [2,1,10,0,7,4,5,0,8,6] [] [] t133624 = true := by
  decide +kernel
def t133623 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133623_ok : checkTreeNode 11 72 11 [2,1,0,0,7,4,5,0,8,6] [10] [] t133623 = true := by
  decide +kernel
def t133622 : CertTree := (.branch false t170046 [(2,t170047),(4,t170048)])
theorem t133622_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,10,8,6] [] [] t133622 = true := by
  dsimp only [t133622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170046_ok,t170047_ok,t170048_ok]
  decide +kernel
def t133621 : CertTree := (.conflictDup 4 6 8 10)
theorem t133621_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,5,0,8,6] [] [] t133621 = true := by
  decide +kernel
def t133620 : CertTree := (.advance 1 3 t170045)
theorem t133620_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,5,0,8,6] [] [] t133620 = true := by
  dsimp only [t133620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170045_ok]
  decide +kernel
def t133619 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133619_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,0,8,6] [10] [] t133619 = true := by
  decide +kernel
def t133618 : CertTree := (.branch false t170042 [(2,t170043),(4,t170044)])
theorem t133618_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,8,10,6] [] [] t133618 = true := by
  dsimp only [t133618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170042_ok,t170043_ok,t170044_ok]
  decide +kernel
def t133617 : CertTree := (.conflictDup 3 5 5 8)
theorem t133617_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,5,8,0,6] [] [] t133617 = true := by
  decide +kernel
def t133616 : CertTree := (.conflictDup 0 3 6 8)
theorem t133616_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,5,8,0,6] [] [] t133616 = true := by
  decide +kernel
def t133615 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133615_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,8,0,6] [10] [] t133615 = true := by
  decide +kernel
def t133614 : CertTree := (.branch false t170039 [(2,t170040),(7,t170041)])
theorem t133614_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,5,0,10,6] [] [] t133614 = true := by
  dsimp only [t133614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170039_ok,t170040_ok,t170041_ok]
  decide +kernel
def t133613 : CertTree := (.conflictDup 3 5 6 8)
theorem t133613_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,5,10,0,6] [] [] t133613 = true := by
  decide +kernel
def t133612 : CertTree := (.conflictDup 2 4 4 7)
theorem t133612_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,5,0,0,6] [] [] t133612 = true := by
  decide +kernel
def t133611 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t133611_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,5,0,0,6] [10] [] t133611 = true := by
  decide +kernel
def t133610 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t133610_ok : checkTreeNode 11 72 11 [2,1,0,0,8,4,5,10,6,7] [] [] t133610 = true := by
  decide +kernel
def t133609 : CertTree := (.branch false t170036 [(2,t170037),(7,t170038)])
theorem t133609_ok : checkTreeNode 11 72 11 [2,1,0,10,8,4,5,0,6,7] [] [] t133609 = true := by
  dsimp only [t133609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170036_ok,t170037_ok,t170038_ok]
  decide +kernel
def t133608 : CertTree := (.conflictDup 0 3 8 10)
theorem t133608_ok : checkTreeNode 11 72 11 [2,1,10,0,8,4,5,0,6,7] [] [] t133608 = true := by
  decide +kernel
def t133607 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133607_ok : checkTreeNode 11 72 11 [2,1,0,0,8,4,5,0,6,7] [10] [] t133607 = true := by
  decide +kernel
def t133606 : CertTree := (.branch false t170033 [(2,t170034),(4,t170035)])
theorem t133606_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,10,6,7] [] [] t133606 = true := by
  dsimp only [t133606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170033_ok,t170034_ok,t170035_ok]
  decide +kernel
def t133605 : CertTree := (.branch false t170030 [(2,t170031),(7,t170032)])
theorem t133605_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,5,0,6,7] [] [] t133605 = true := by
  dsimp only [t133605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170030_ok,t170031_ok,t170032_ok]
  decide +kernel
def t133604 : CertTree := (.conflictDup 0 3 8 10)
theorem t133604_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,5,0,6,7] [] [] t133604 = true := by
  decide +kernel
def t133603 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133603_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,5,0,6,7] [10] [] t133603 = true := by
  decide +kernel
def t133602 : CertTree := (.conflictDup 4 7 7 9)
theorem t133602_ok : checkTreeNode 11 72 11 [2,1,0,0,7,4,5,10,6,8] [] [] t133602 = true := by
  decide +kernel
def t133601 : CertTree := (.advance 4 6 t170029)
theorem t133601_ok : checkTreeNode 11 72 11 [2,1,0,10,7,4,5,0,6,8] [] [] t133601 = true := by
  dsimp only [t133601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170029_ok]
  decide +kernel
def t133600 : CertTree := (.conflictDup 1 3 4 6)
theorem t133600_ok : checkTreeNode 11 72 11 [2,1,10,0,7,4,5,0,6,8] [] [] t133600 = true := by
  decide +kernel
def t133599 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133599_ok : checkTreeNode 11 72 11 [2,1,0,0,7,4,5,0,6,8] [10] [] t133599 = true := by
  decide +kernel
def t133598 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t133598_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,10,6,8] [] [] t133598 = true := by
  decide +kernel
def t133597 : CertTree := (.conflictDup 4 6 8 10)
theorem t133597_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,5,0,6,8] [] [] t133597 = true := by
  decide +kernel
def t133596 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t133596_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,5,0,6,8] [] [] t133596 = true := by
  decide +kernel
def t133595 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133595_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,5,0,6,8] [10] [] t133595 = true := by
  decide +kernel
def t133594 : CertTree := (.conflictDup 6 8 8 10)
theorem t133594_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,5,10,8,7] [] [] t133594 = true := by
  decide +kernel
def t133593 : CertTree := (.branch false t170026 [(2,t170027),(7,t170028)])
theorem t133593_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,5,0,8,7] [] [] t133593 = true := by
  dsimp only [t133593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170026_ok,t170027_ok,t170028_ok]
  decide +kernel
def t133592 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t133592_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,5,0,8,7] [] [] t133592 = true := by
  decide +kernel
def t133591 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133591_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,5,0,8,7] [10] [] t133591 = true := by
  decide +kernel
def t133590 : CertTree := (.conflictDup 6 8 8 10)
theorem t133590_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,5,10,7,8] [] [] t133590 = true := by
  decide +kernel
def t133589 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t133589_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,5,0,7,8] [] [] t133589 = true := by
  decide +kernel
def t133588 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t133588_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,5,0,7,8] [] [] t133588 = true := by
  decide +kernel
def t133587 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133587_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,5,0,7,8] [10] [] t133587 = true := by
  decide +kernel
def t94057 : CertTree := (.branch false t133635 [(2,t133636),(3,t133637),(7,t133638)])
theorem t94057_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,5,0,7,6] [] [] t94057 = true := by
  dsimp only [t94057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133635_ok,t133636_ok,t133637_ok,t133638_ok]
  decide +kernel
def t94056 : CertTree := (.branch false t133631 [(2,t133632),(4,t133633),(7,t133634)])
theorem t94056_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,5,0,7,6] [] [] t94056 = true := by
  dsimp only [t94056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133631_ok,t133632_ok,t133633_ok,t133634_ok]
  decide +kernel
def t94055 : CertTree := (.branch false t133627 [(2,t133628),(4,t133629),(8,t133630)])
theorem t94055_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,5,7,0,6] [] [] t94055 = true := by
  dsimp only [t94055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133627_ok,t133628_ok,t133629_ok,t133630_ok]
  decide +kernel
def t94054 : CertTree := (.branch false t133623 [(2,t133624),(3,t133625),(7,t133626)])
theorem t94054_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,5,0,8,6] [] [] t94054 = true := by
  dsimp only [t94054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133623_ok,t133624_ok,t133625_ok,t133626_ok]
  decide +kernel
def t94053 : CertTree := (.branch false t133619 [(2,t133620),(4,t133621),(7,t133622)])
theorem t94053_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,5,0,8,6] [] [] t94053 = true := by
  dsimp only [t94053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133619_ok,t133620_ok,t133621_ok,t133622_ok]
  decide +kernel
def t94052 : CertTree := (.branch false t133615 [(2,t133616),(4,t133617),(8,t133618)])
theorem t94052_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,5,8,0,6] [] [] t94052 = true := by
  dsimp only [t94052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133615_ok,t133616_ok,t133617_ok,t133618_ok]
  decide +kernel
def t94051 : CertTree := (.branch false t133611 [(2,t133612),(7,t133613),(8,t133614)])
theorem t94051_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,5,0,0,6] [] [] t94051 = true := by
  dsimp only [t94051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133611_ok,t133612_ok,t133613_ok,t133614_ok]
  decide +kernel
def t94050 : CertTree := (.branch false t133607 [(2,t133608),(3,t133609),(7,t133610)])
theorem t94050_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,5,0,6,7] [] [] t94050 = true := by
  dsimp only [t94050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133607_ok,t133608_ok,t133609_ok,t133610_ok]
  decide +kernel
def t94049 : CertTree := (.branch false t133603 [(2,t133604),(4,t133605),(7,t133606)])
theorem t94049_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,5,0,6,7] [] [] t94049 = true := by
  dsimp only [t94049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133603_ok,t133604_ok,t133605_ok,t133606_ok]
  decide +kernel
def t94048 : CertTree := (.branch false t133599 [(2,t133600),(3,t133601),(7,t133602)])
theorem t94048_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,5,0,6,8] [] [] t94048 = true := by
  dsimp only [t94048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133599_ok,t133600_ok,t133601_ok,t133602_ok]
  decide +kernel
def t94047 : CertTree := (.branch false t133595 [(2,t133596),(4,t133597),(7,t133598)])
theorem t94047_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,5,0,6,8] [] [] t94047 = true := by
  dsimp only [t94047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133595_ok,t133596_ok,t133597_ok,t133598_ok]
  decide +kernel
def t94046 : CertTree := (.branch false t133591 [(2,t133592),(4,t133593),(7,t133594)])
theorem t94046_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,5,0,8,7] [] [] t94046 = true := by
  dsimp only [t94046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133591_ok,t133592_ok,t133593_ok,t133594_ok]
  decide +kernel
def t94045 : CertTree := (.branch false t133587 [(2,t133588),(4,t133589),(7,t133590)])
theorem t94045_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,5,0,7,8] [] [] t94045 = true := by
  dsimp only [t94045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133587_ok,t133588_ok,t133589_ok,t133590_ok]
  decide +kernel
def t57144 : CertTree := (.conflictDup 6 8 8 10)
theorem t57144_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,8,7,6] [] [] t57144 = true := by
  decide +kernel
def t57143 : CertTree := (.advance 5 7 t94057)
theorem t57143_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,5,0,7,6] [] [] t57143 = true := by
  dsimp only [t57143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94057_ok]
  decide +kernel
def t57142 : CertTree := (.advance 5 7 t94056)
theorem t57142_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,5,0,7,6] [] [] t57142 = true := by
  dsimp only [t57142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94056_ok]
  decide +kernel
def t57141 : CertTree := (.conflictDup 1 3 5 7)
theorem t57141_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,5,0,7,6] [] [] t57141 = true := by
  decide +kernel
def t57140 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57140_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,0,7,6] [8] [] t57140 = true := by
  decide +kernel
def t57139 : CertTree := (.dual 9999 [(1333,p 0x44f24418820c2),(667,p 0x2c91c318818c2)] [])
theorem t57139_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,7,8,6] [] [] t57139 = true := by
  decide +kernel
def t57138 : CertTree := (.conflictDup 4 6 6 8)
theorem t57138_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,5,7,0,6] [] [] t57138 = true := by
  decide +kernel
def t57137 : CertTree := (.advance 5 7 t94055)
theorem t57137_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,5,7,0,6] [] [] t57137 = true := by
  dsimp only [t57137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94055_ok]
  decide +kernel
def t57136 : CertTree := (.conflictDup 1 3 5 7)
theorem t57136_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,5,7,0,6] [] [] t57136 = true := by
  decide +kernel
def t57135 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57135_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,7,0,6] [8] [] t57135 = true := by
  decide +kernel
def t57134 : CertTree := (.advance 5 7 t94054)
theorem t57134_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,0,8,6] [] [] t57134 = true := by
  dsimp only [t57134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94054_ok]
  decide +kernel
def t57133 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t57133_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,8,0,6] [] [] t57133 = true := by
  decide +kernel
def t57132 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t57132_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,5,0,0,6] [] [] t57132 = true := by
  decide +kernel
def t57131 : CertTree := (.conflictDup 1 3 5 7)
theorem t57131_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,5,0,0,6] [] [] t57131 = true := by
  decide +kernel
def t57130 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57130_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,0,0,6] [8] [] t57130 = true := by
  decide +kernel
def t57129 : CertTree := (.advance 5 7 t94053)
theorem t57129_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,0,8,6] [] [] t57129 = true := by
  dsimp only [t57129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94053_ok]
  decide +kernel
def t57128 : CertTree := (.advance 5 7 t94052)
theorem t57128_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,8,0,6] [] [] t57128 = true := by
  dsimp only [t57128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94052_ok]
  decide +kernel
def t57127 : CertTree := (.advance 5 7 t94051)
theorem t57127_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,5,0,0,6] [] [] t57127 = true := by
  dsimp only [t57127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94051_ok]
  decide +kernel
def t57126 : CertTree := (.conflictDup 1 3 5 7)
theorem t57126_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,5,0,0,6] [] [] t57126 = true := by
  decide +kernel
def t57125 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57125_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,0,0,6] [8] [] t57125 = true := by
  decide +kernel
def t57124 : CertTree := (.conflictDup 6 8 8 10)
theorem t57124_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,8,6,7] [] [] t57124 = true := by
  decide +kernel
def t57123 : CertTree := (.advance 5 7 t94050)
theorem t57123_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,5,0,6,7] [] [] t57123 = true := by
  dsimp only [t57123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94050_ok]
  decide +kernel
def t57122 : CertTree := (.advance 5 7 t94049)
theorem t57122_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,5,0,6,7] [] [] t57122 = true := by
  dsimp only [t57122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94049_ok]
  decide +kernel
def t57121 : CertTree := (.conflictDup 1 3 5 7)
theorem t57121_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,5,0,6,7] [] [] t57121 = true := by
  decide +kernel
def t57120 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57120_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,5,0,6,7] [8] [] t57120 = true := by
  decide +kernel
def t57119 : CertTree := (.advance 5 7 t94048)
theorem t57119_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,0,6,8] [] [] t57119 = true := by
  dsimp only [t57119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94048_ok]
  decide +kernel
def t57118 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57118_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,8,6,0] [] [] t57118 = true := by
  decide +kernel
def t57117 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57117_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,5,0,6,0] [] [] t57117 = true := by
  decide +kernel
def t57116 : CertTree := (.conflictDup 1 3 5 7)
theorem t57116_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,5,0,6,0] [] [] t57116 = true := by
  decide +kernel
def t57115 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57115_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,5,0,6,0] [8] [] t57115 = true := by
  decide +kernel
def t57114 : CertTree := (.advance 5 7 t94047)
theorem t57114_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,0,6,8] [] [] t57114 = true := by
  dsimp only [t57114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94047_ok]
  decide +kernel
def t57113 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57113_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,8,6,0] [] [] t57113 = true := by
  decide +kernel
def t57112 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57112_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,5,0,6,0] [] [] t57112 = true := by
  decide +kernel
def t57111 : CertTree := (.conflictDup 1 3 5 7)
theorem t57111_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,5,0,6,0] [] [] t57111 = true := by
  decide +kernel
def t57110 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57110_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,5,0,6,0] [8] [] t57110 = true := by
  decide +kernel
def t57109 : CertTree := (.conflictDup 4 7 8 10)
theorem t57109_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,5,0,8,7] [] [] t57109 = true := by
  decide +kernel
def t57108 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t57108_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,5,8,0,7] [] [] t57108 = true := by
  decide +kernel
def t57107 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t57107_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,5,0,0,7] [] [] t57107 = true := by
  decide +kernel
def t57106 : CertTree := (.conflictDup 1 3 5 7)
theorem t57106_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,5,0,0,7] [] [] t57106 = true := by
  decide +kernel
def t57105 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57105_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,5,0,0,7] [8] [] t57105 = true := by
  decide +kernel
def t57104 : CertTree := (.advance 5 7 t94046)
theorem t57104_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,0,8,7] [] [] t57104 = true := by
  dsimp only [t57104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94046_ok]
  decide +kernel
def t57103 : CertTree := (.dual 10002 [(833,p 0x54a4a04a4e252622394824418820c2),(834,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t57103_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,8,0,7] [] [] t57103 = true := by
  decide +kernel
def t57102 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t57102_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,5,0,0,7] [] [] t57102 = true := by
  decide +kernel
def t57101 : CertTree := (.conflictDup 1 3 5 7)
theorem t57101_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,5,0,0,7] [] [] t57101 = true := by
  decide +kernel
def t57100 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57100_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,0,0,7] [8] [] t57100 = true := by
  decide +kernel
def t57099 : CertTree := (.advance 5 7 t94045)
theorem t57099_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,0,7,8] [] [] t57099 = true := by
  dsimp only [t57099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94045_ok]
  decide +kernel
def t57098 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57098_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,8,7,0] [] [] t57098 = true := by
  decide +kernel
def t57097 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57097_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,5,0,7,0] [] [] t57097 = true := by
  decide +kernel
def t57096 : CertTree := (.conflictDup 1 3 5 7)
theorem t57096_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,5,0,7,0] [] [] t57096 = true := by
  decide +kernel
def t57095 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57095_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,5,0,7,0] [8] [] t57095 = true := by
  decide +kernel
def t29351 : CertTree := (.branch false t57140 [(2,t57141),(3,t57142),(4,t57143),(7,t57144)])
theorem t29351_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,0,7,6] [] [] t29351 = true := by
  dsimp only [t29351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57140_ok,t57141_ok,t57142_ok,t57143_ok,t57144_ok]
  decide +kernel
def t29350 : CertTree := (.branch false t57135 [(2,t57136),(3,t57137),(4,t57138),(8,t57139)])
theorem t29350_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,7,0,6] [] [] t29350 = true := by
  dsimp only [t29350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57135_ok,t57136_ok,t57137_ok,t57138_ok,t57139_ok]
  decide +kernel
def t29349 : CertTree := (.branch false t57130 [(2,t57131),(3,t57132),(7,t57133),(8,t57134)])
theorem t29349_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,5,0,0,6] [] [] t29349 = true := by
  dsimp only [t29349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57130_ok,t57131_ok,t57132_ok,t57133_ok,t57134_ok]
  decide +kernel
def t29348 : CertTree := (.branch false t57125 [(2,t57126),(4,t57127),(7,t57128),(8,t57129)])
theorem t29348_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,5,0,0,6] [] [] t29348 = true := by
  dsimp only [t29348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57125_ok,t57126_ok,t57127_ok,t57128_ok,t57129_ok]
  decide +kernel
def t29347 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t29347_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,5,0,0,6] [] [] t29347 = true := by
  decide +kernel
def t29346 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t29346_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,0,0,6] [7] [] t29346 = true := by
  decide +kernel
def t29345 : CertTree := (.branch false t57120 [(2,t57121),(3,t57122),(4,t57123),(7,t57124)])
theorem t29345_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,0,6,7] [] [] t29345 = true := by
  dsimp only [t29345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57120_ok,t57121_ok,t57122_ok,t57123_ok,t57124_ok]
  decide +kernel
def t29344 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29344_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,7,6,0] [] [] t29344 = true := by
  decide +kernel
def t29343 : CertTree := (.branch false t57115 [(2,t57116),(3,t57117),(7,t57118),(9,t57119)])
theorem t29343_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,5,0,6,0] [] [] t29343 = true := by
  dsimp only [t29343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57115_ok,t57116_ok,t57117_ok,t57118_ok,t57119_ok]
  decide +kernel
def t29342 : CertTree := (.branch false t57110 [(2,t57111),(4,t57112),(7,t57113),(9,t57114)])
theorem t29342_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,5,0,6,0] [] [] t29342 = true := by
  dsimp only [t29342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57110_ok,t57111_ok,t57112_ok,t57113_ok,t57114_ok]
  decide +kernel
def t29341 : CertTree := (.dual 10002 [(455,p 0x1529492a520e25061e58841842082102),(909,p 0xa94a49325071e58841842082102),(1363,p 0x2a529225081a2108),(1818,p 0x152949162108)] [])
theorem t29341_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,5,0,6,0] [] [] t29341 = true := by
  decide +kernel
def t29340 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29340_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,5,0,6,0] [7] [] t29340 = true := by
  decide +kernel
def t29339 : CertTree := (.branch false t57105 [(2,t57106),(3,t57107),(7,t57108),(8,t57109)])
theorem t29339_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,5,0,0,7] [] [] t29339 = true := by
  dsimp only [t29339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57105_ok,t57106_ok,t57107_ok,t57108_ok,t57109_ok]
  decide +kernel
def t29338 : CertTree := (.dual 9997 [(175,p 0x1529492a520e29061482913c718838c2),(351,p 0x1529492a520e290614829134618830c2),(1053,p 0x54a524990838b1c318818c2)] [])
theorem t29338_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,5,0,7,0] [] [] t29338 = true := by
  decide +kernel
def t29337 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29337_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,5,7,0,0] [] [] t29337 = true := by
  decide +kernel
def t29336 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29336_ok : checkTreeNode 11 72 8 [2,1,0,7,6,4,5,0,0,0] [] [] t29336 = true := by
  decide +kernel
def t29335 : CertTree := (.conflictDup 0 3 4 6)
theorem t29335_ok : checkTreeNode 11 72 8 [2,1,7,0,6,4,5,0,0,0] [] [] t29335 = true := by
  decide +kernel
def t29334 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29334_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,5,0,0,0] [7] [] t29334 = true := by
  decide +kernel
def t29333 : CertTree := (.branch false t57100 [(2,t57101),(4,t57102),(7,t57103),(8,t57104)])
theorem t29333_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,5,0,0,7] [] [] t29333 = true := by
  dsimp only [t29333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57100_ok,t57101_ok,t57102_ok,t57103_ok,t57104_ok]
  decide +kernel
def t29332 : CertTree := (.branch false t57095 [(2,t57096),(4,t57097),(7,t57098),(9,t57099)])
theorem t29332_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,5,0,7,0] [] [] t29332 = true := by
  dsimp only [t29332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57095_ok,t57096_ok,t57097_ok,t57098_ok,t57099_ok]
  decide +kernel
def t29331 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29331_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,5,7,0,0] [] [] t29331 = true := by
  decide +kernel
def t29330 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29330_ok : checkTreeNode 11 72 8 [2,1,0,6,7,4,5,0,0,0] [] [] t29330 = true := by
  decide +kernel
def t29329 : CertTree := (.dual 30 [(1,p 0x1555529071483111ca40c51852882942),(2,p 0x55554a41c420c3c62902946),(2,p 0x55529081a2948),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29329_ok : checkTreeNode 11 72 8 [2,1,7,6,0,4,5,0,0,0] [] [] t29329 = true := by
  decide +kernel
def t29328 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29328_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,5,0,0,0] [7] [] t29328 = true := by
  decide +kernel
def t12192 : CertTree := (.branch false t29346 [(2,t29347),(3,t29348),(4,t29349),(7,t29350),(8,t29351)])
theorem t12192_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,5,0,0,6] [] [] t12192 = true := by
  dsimp only [t12192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29346_ok,t29347_ok,t29348_ok,t29349_ok,t29350_ok,t29351_ok]
  decide +kernel
def t12191 : CertTree := (.branch false t29340 [(2,t29341),(3,t29342),(4,t29343),(7,t29344),(9,t29345)])
theorem t12191_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,5,0,6,0] [] [] t12191 = true := by
  dsimp only [t12191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29340_ok,t29341_ok,t29342_ok,t29343_ok,t29344_ok,t29345_ok]
  decide +kernel
def t12190 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t12190_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,5,6,0,0] [] [] t12190 = true := by
  decide +kernel
def t12189 : CertTree := (.branch false t29334 [(2,t29335),(3,t29336),(7,t29337),(8,t29338),(9,t29339)])
theorem t12189_ok : checkTreeNode 11 72 7 [2,1,0,0,6,4,5,0,0,0] [] [] t12189 = true := by
  dsimp only [t12189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29334_ok,t29335_ok,t29336_ok,t29337_ok,t29338_ok,t29339_ok]
  decide +kernel
def t12188 : CertTree := (.branch false t29328 [(2,t29329),(4,t29330),(7,t29331),(8,t29332),(9,t29333)])
theorem t12188_ok : checkTreeNode 11 72 7 [2,1,0,6,0,4,5,0,0,0] [] [] t12188 = true := by
  dsimp only [t12188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29328_ok,t29329_ok,t29330_ok,t29331_ok,t29332_ok,t29333_ok]
  decide +kernel
def t12187 : CertTree := (.conflictDup 0 3 5 7)
theorem t12187_ok : checkTreeNode 11 72 7 [2,1,6,0,0,4,5,0,0,0] [] [] t12187 = true := by
  decide +kernel
def t12186 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12186_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,5,0,0,0] [6] [] t12186 = true := by
  decide +kernel
def t3822 : CertTree := (.branch false t12186 [(2,t12187),(3,t12188),(4,t12189),(7,t12190),(8,t12191),(9,t12192)])
theorem t3822_ok : checkTreeNode 11 72 6 [2,1,0,0,0,4,5,0,0,0] [] [] t3822 = true := by
  dsimp only [t3822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12186_ok,t12187_ok,t12188_ok,t12189_ok,t12190_ok,t12191_ok,t12192_ok]
  decide +kernel
end Pure11L72
