import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208701 : CertTree := (.conflictDup 4 6 7 9)
theorem t208701_ok : checkTreeNode 12 85 16 [1,7,0,5,13,4,6,15,2,9,3] [] [] t208701 = true := by
  decide +kernel
def t208700 : CertTree := (.conflictDup 0 3 4 7)
theorem t208700_ok : checkTreeNode 12 85 16 [1,7,15,5,13,4,6,0,2,9,3] [] [] t208700 = true := by
  decide +kernel
def t208699 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208699_ok : checkTreeNode 12 85 16 [1,7,0,5,13,4,6,0,2,9,3] [15] [] t208699 = true := by
  decide +kernel
def t208698 : CertTree := (.conflictDup 0 4 7 10)
theorem t208698_ok : checkTreeNode 12 85 16 [1,7,13,5,0,4,6,15,2,9,3] [] [] t208698 = true := by
  decide +kernel
def t208697 : CertTree := (.conflictDup 1 4 4 7)
theorem t208697_ok : checkTreeNode 12 85 16 [1,7,13,5,15,4,6,0,2,9,3] [] [] t208697 = true := by
  decide +kernel
def t208696 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208696_ok : checkTreeNode 12 85 16 [1,7,13,5,0,4,6,0,2,9,3] [15] [] t208696 = true := by
  decide +kernel
def t203077 : CertTree := (.conflictDup 0 3 6 8)
theorem t203077_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,5,14,2,10,3] [] [] t203077 = true := by
  decide +kernel
def t203076 : CertTree := (.conflictDup 1 3 4 6)
theorem t203076_ok : checkTreeNode 12 85 15 [1,7,11,6,14,4,5,0,2,10,3] [] [] t203076 = true := by
  decide +kernel
def t203075 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203075_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,5,0,2,10,3] [14] [] t203075 = true := by
  decide +kernel
def t203074 : CertTree := (.conflictDup 0 4 7 10)
theorem t203074_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,5,14,2,10,3] [] [] t203074 = true := by
  decide +kernel
def t203073 : CertTree := (.conflictDup 0 3 4 6)
theorem t203073_ok : checkTreeNode 12 85 15 [1,6,11,8,14,4,5,0,2,10,3] [] [] t203073 = true := by
  decide +kernel
def t203072 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203072_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,5,0,2,10,3] [14] [] t203072 = true := by
  decide +kernel
def t203071 : CertTree := (.branch false t208699 [(2,t208700),(7,t208701)])
theorem t203071_ok : checkTreeNode 12 85 15 [1,7,0,5,13,4,6,0,2,9,3] [] [] t203071 = true := by
  dsimp only [t203071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208699_ok,t208700_ok,t208701_ok]
  decide +kernel
def t203070 : CertTree := (.branch false t208696 [(4,t208697),(7,t208698)])
theorem t203070_ok : checkTreeNode 12 85 15 [1,7,13,5,0,4,6,0,2,9,3] [] [] t203070 = true := by
  dsimp only [t203070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208696_ok,t208697_ok,t208698_ok]
  decide +kernel
def t190082 : CertTree := (.branch false t203075 [(4,t203076),(7,t203077)])
theorem t190082_ok : checkTreeNode 12 85 14 [1,7,11,6,0,4,5,0,2,10,3] [] [] t190082 = true := by
  dsimp only [t190082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203075_ok,t203076_ok,t203077_ok]
  decide +kernel
def t190081 : CertTree := (.branch false t203072 [(4,t203073),(7,t203074)])
theorem t190081_ok : checkTreeNode 12 85 14 [1,6,11,8,0,4,5,0,2,10,3] [] [] t190081 = true := by
  dsimp only [t190081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203072_ok,t203073_ok,t203074_ok]
  decide +kernel
def t190080 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190080_ok : checkTreeNode 12 85 14 [1,7,0,5,0,4,6,13,2,9,3] [] [] t190080 = true := by
  decide +kernel
def t190079 : CertTree := (.advance 8 11 t203071)
theorem t190079_ok : checkTreeNode 12 85 14 [1,7,0,5,13,4,6,0,2,9,3] [] [] t190079 = true := by
  dsimp only [t190079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203071_ok]
  decide +kernel
def t190078 : CertTree := (.advance 8 11 t203070)
theorem t190078_ok : checkTreeNode 12 85 14 [1,7,13,5,0,4,6,0,2,9,3] [] [] t190078 = true := by
  dsimp only [t190078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203070_ok]
  decide +kernel
def t190077 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190077_ok : checkTreeNode 12 85 14 [1,7,0,5,0,4,6,0,2,9,3] [13] [] t190077 = true := by
  decide +kernel
def t164113 : CertTree := (.advance 9 11 t190082)
theorem t164113_ok : checkTreeNode 12 85 13 [1,7,11,6,0,4,5,0,2,10,3] [] [] t164113 = true := by
  dsimp only [t164113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190082_ok]
  decide +kernel
def t164112 : CertTree := (.advance 9 11 t190081)
theorem t164112_ok : checkTreeNode 12 85 13 [1,6,11,8,0,4,5,0,2,10,3] [] [] t164112 = true := by
  dsimp only [t164112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190081_ok]
  decide +kernel
def t164111 : CertTree := (.conflictDup 1 3 8 11)
theorem t164111_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,0,8,2,12,3] [] [] t164111 = true := by
  decide +kernel
def t164110 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t164110_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,12,8,2,0,3] [] [] t164110 = true := by
  decide +kernel
def t164109 : CertTree := (.conflictDup 1 3 3 5)
theorem t164109_ok : checkTreeNode 12 85 13 [1,6,11,12,5,4,0,8,2,0,3] [] [] t164109 = true := by
  decide +kernel
def t164108 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t164108_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,0,8,2,0,3] [12] [] t164108 = true := by
  decide +kernel
def t164107 : CertTree := (.branch false t190077 [(2,t190078),(4,t190079),(7,t190080)])
theorem t164107_ok : checkTreeNode 12 85 13 [1,7,0,5,0,4,6,0,2,9,3] [] [] t164107 = true := by
  dsimp only [t164107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190077_ok,t190078_ok,t190079_ok,t190080_ok]
  decide +kernel
def t126687 : CertTree := (.conflictDup 7 9 9 11)
theorem t126687_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,5,11,2,10,3] [] [] t126687 = true := by
  decide +kernel
def t126686 : CertTree := (.conflictDup 4 6 8 11)
theorem t126686_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,5,0,2,10,3] [] [] t126686 = true := by
  decide +kernel
def t126685 : CertTree := (.advance 8 10 t164113)
theorem t126685_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,5,0,2,10,3] [] [] t126685 = true := by
  dsimp only [t126685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164113_ok]
  decide +kernel
def t126684 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126684_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,5,0,2,10,3] [11] [] t126684 = true := by
  decide +kernel
def t126683 : CertTree := (.conflictDup 7 9 9 11)
theorem t126683_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,5,11,2,10,3] [] [] t126683 = true := by
  decide +kernel
def t126682 : CertTree := (.conflictDup 4 6 8 11)
theorem t126682_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,5,0,2,10,3] [] [] t126682 = true := by
  decide +kernel
def t126681 : CertTree := (.advance 8 10 t164112)
theorem t126681_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,5,0,2,10,3] [] [] t126681 = true := by
  dsimp only [t126681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164112_ok]
  decide +kernel
def t126680 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126680_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,5,0,2,10,3] [11] [] t126680 = true := by
  decide +kernel
def t126679 : CertTree := (.conflictDup 1 3 8 11)
theorem t126679_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,0,2,11,3] [] [] t126679 = true := by
  decide +kernel
def t126678 : CertTree := (.conflictDup 2 4 6 9)
theorem t126678_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,11,2,0,3] [] [] t126678 = true := by
  decide +kernel
def t126677 : CertTree := (.dual 20 [(1,p 0x2e5a925c941c4a0c),(3,p 0x2e5a924c841c420c)] [])
theorem t126677_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,5,0,2,0,3] [] [] t126677 = true := by
  decide +kernel
def t126676 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t126676_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,0,2,0,3] [11] [] t126676 = true := by
  decide +kernel
def t126675 : CertTree := (.dual 5 [(1,p 0x131ce60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t126675_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,8,2,11,3] [] [] t126675 = true := by
  decide +kernel
def t126674 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t126674_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,11,8,2,0,3] [] [] t126674 = true := by
  decide +kernel
def t126673 : CertTree := (.dual 12 [(1,p 0xb96a48b520b92730939439c834618830c2)] [])
theorem t126673_ok : checkTreeNode 12 85 12 [1,6,0,11,5,4,0,8,2,0,3] [] [] t126673 = true := by
  decide +kernel
def t126672 : CertTree := (.branch false t164108 [(3,t164109),(6,t164110),(9,t164111)])
theorem t126672_ok : checkTreeNode 12 85 12 [1,6,11,0,5,4,0,8,2,0,3] [] [] t126672 = true := by
  dsimp only [t126672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164108_ok,t164109_ok,t164110_ok,t164111_ok]
  decide +kernel
def t126671 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t126671_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,8,2,0,3] [11] [] t126671 = true := by
  decide +kernel
def t126670 : CertTree := (.advance 9 11 t164107)
theorem t126670_ok : checkTreeNode 12 85 12 [1,7,0,5,0,4,6,0,2,9,3] [] [] t126670 = true := by
  dsimp only [t126670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164107_ok]
  decide +kernel
def t89864 : CertTree := (.branch false t126684 [(2,t126685),(4,t126686),(7,t126687)])
theorem t89864_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,0,2,10,3] [] [] t89864 = true := by
  dsimp only [t89864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126684_ok,t126685_ok,t126686_ok,t126687_ok]
  decide +kernel
def t89863 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t89863_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,10,2,0,3] [] [] t89863 = true := by
  decide +kernel
def t89862 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t89862_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,5,0,2,0,3] [] [] t89862 = true := by
  decide +kernel
def t89861 : CertTree := (.dual 7 [(1,p 0x2e5a9254941c4a0c3c72902946)] [])
theorem t89861_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,5,0,2,0,3] [] [] t89861 = true := by
  decide +kernel
def t89860 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t89860_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,0,2,0,3] [10] [] t89860 = true := by
  decide +kernel
def t89859 : CertTree := (.branch false t126680 [(2,t126681),(4,t126682),(7,t126683)])
theorem t89859_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,0,2,10,3] [] [] t89859 = true := by
  dsimp only [t89859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126680_ok,t126681_ok,t126682_ok,t126683_ok]
  decide +kernel
def t89858 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t89858_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,10,2,0,3] [] [] t89858 = true := by
  decide +kernel
def t89857 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t89857_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,5,0,2,0,3] [] [] t89857 = true := by
  decide +kernel
def t89856 : CertTree := (.branch false t126676 [(4,t126677),(7,t126678),(9,t126679)])
theorem t89856_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,5,0,2,0,3] [] [] t89856 = true := by
  dsimp only [t89856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126676_ok,t126677_ok,t126678_ok,t126679_ok]
  decide +kernel
def t89855 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t89855_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,0,2,0,3] [10] [] t89855 = true := by
  decide +kernel
def t89854 : CertTree := (.conflictDup 0 3 8 11)
theorem t89854_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,0,2,10,3] [] [] t89854 = true := by
  decide +kernel
def t89853 : CertTree := (.conflictDup 0 3 6 8)
theorem t89853_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,10,2,0,3] [] [] t89853 = true := by
  decide +kernel
def t89852 : CertTree := (.conflictDup 1 3 4 6)
theorem t89852_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,5,0,2,0,3] [] [] t89852 = true := by
  decide +kernel
def t89851 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e25061e3148),(834,p 0x172d49264a0e21061e3148),(833,p 0xb96a488420314a)] [])
theorem t89851_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,5,0,2,0,3] [] [] t89851 = true := by
  decide +kernel
def t89850 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t89850_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,0,2,0,3] [10] [] t89850 = true := by
  decide +kernel
def t89849 : CertTree := (.branch false t126671 [(2,t126672),(3,t126673),(6,t126674),(9,t126675)])
theorem t89849_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,8,2,0,3] [] [] t89849 = true := by
  dsimp only [t89849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126671_ok,t126672_ok,t126673_ok,t126674_ok,t126675_ok]
  decide +kernel
def t89848 : CertTree := (.advance 8 10 t126670)
theorem t89848_ok : checkTreeNode 12 85 11 [1,7,0,5,0,4,6,0,2,9,3] [] [] t89848 = true := by
  dsimp only [t89848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126670_ok]
  decide +kernel
def t54134 : CertTree := (.branch false t89860 [(2,t89861),(4,t89862),(7,t89863),(9,t89864)])
theorem t54134_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,5,0,2,0,3] [] [] t54134 = true := by
  dsimp only [t54134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89860_ok,t89861_ok,t89862_ok,t89863_ok,t89864_ok]
  decide +kernel
def t54133 : CertTree := (.branch false t89855 [(2,t89856),(4,t89857),(7,t89858),(9,t89859)])
theorem t54133_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,5,0,2,0,3] [] [] t54133 = true := by
  dsimp only [t54133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89855_ok,t89856_ok,t89857_ok,t89858_ok,t89859_ok]
  decide +kernel
def t54132 : CertTree := (.branch false t89850 [(3,t89851),(4,t89852),(7,t89853),(9,t89854)])
theorem t54132_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,5,0,2,0,3] [] [] t54132 = true := by
  dsimp only [t54132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89850_ok,t89851_ok,t89852_ok,t89853_ok,t89854_ok]
  decide +kernel
def t54131 : CertTree := (.advance 7 9 t89849)
theorem t54131_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,0,8,2,0,3] [] [] t54131 = true := by
  dsimp only [t54131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89849_ok]
  decide +kernel
def t54130 : CertTree := (.advance 5 7 t89848)
theorem t54130_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,0,2,9,3] [] [] t54130 = true := by
  dsimp only [t54130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89848_ok]
  decide +kernel
def t54129 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54129_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,9,2,0,3] [] [] t54129 = true := by
  decide +kernel
def t54128 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54128_ok : checkTreeNode 12 85 10 [1,7,0,5,9,4,6,0,2,0,3] [] [] t54128 = true := by
  decide +kernel
def t54127 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54127_ok : checkTreeNode 12 85 10 [1,7,9,5,0,4,6,0,2,0,3] [] [] t54127 = true := by
  decide +kernel
def t54126 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54126_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,0,2,0,3] [9] [] t54126 = true := by
  decide +kernel
def t54125 : CertTree := (.conflictDup 7 9 9 11)
theorem t54125_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,9,2,8,3] [] [] t54125 = true := by
  decide +kernel
def t54124 : CertTree := (.conflictDup 5 7 8 11)
theorem t54124_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,0,2,8,3] [] [] t54124 = true := by
  decide +kernel
def t54123 : CertTree := (.conflictDup 4 6 8 11)
theorem t54123_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,0,2,8,3] [] [] t54123 = true := by
  decide +kernel
def t54122 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t54122_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,0,2,8,3] [] [] t54122 = true := by
  decide +kernel
def t54121 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54121_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,0,2,8,3] [9] [] t54121 = true := by
  decide +kernel
def t54120 : CertTree := (.conflictDup 5 7 9 11)
theorem t54120_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,0,2,9,3] [] [] t54120 = true := by
  decide +kernel
def t54119 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54119_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,9,2,0,3] [] [] t54119 = true := by
  decide +kernel
def t54118 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54118_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,8,0,2,0,3] [] [] t54118 = true := by
  decide +kernel
def t54117 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54117_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,8,0,2,0,3] [] [] t54117 = true := by
  decide +kernel
def t54116 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54116_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,0,2,0,3] [9] [] t54116 = true := by
  decide +kernel
def t28853 : CertTree := (.advance 5 7 t54134)
theorem t28853_ok : checkTreeNode 12 85 9 [1,7,0,6,0,4,5,0,2,0,3] [] [] t28853 = true := by
  dsimp only [t28853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54134_ok]
  decide +kernel
def t28852 : CertTree := (.dual 3335 [(145,p 0x5cb41c5a0c4cd24418820c2),(145,p 0x5ca41c4a0c3c924318818c2),(1884,p 0x59218c6)] [])
theorem t28852_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,0,2,8,3] [] [] t28852 = true := by
  decide +kernel
def t28851 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28851_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,8,2,0,3] [] [] t28851 = true := by
  decide +kernel
def t28850 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x172d4912840b1c318818c2)] [])
theorem t28850_ok : checkTreeNode 12 85 9 [1,6,0,0,8,4,5,0,2,0,3] [] [] t28850 = true := by
  decide +kernel
def t28849 : CertTree := (.advance 5 7 t54133)
theorem t28849_ok : checkTreeNode 12 85 9 [1,6,0,8,0,4,5,0,2,0,3] [] [] t28849 = true := by
  dsimp only [t28849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54133_ok]
  decide +kernel
def t28848 : CertTree := (.advance 5 7 t54132)
theorem t28848_ok : checkTreeNode 12 85 9 [1,6,8,0,0,4,5,0,2,0,3] [] [] t28848 = true := by
  dsimp only [t28848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54132_ok]
  decide +kernel
def t28847 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28847_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,0,2,0,3] [8] [] t28847 = true := by
  decide +kernel
def t28846 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28846_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,0,2,8,3] [] [] t28846 = true := by
  decide +kernel
def t28845 : CertTree := (.advance 4 6 t54131)
theorem t28845_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,8,2,0,3] [] [] t28845 = true := by
  dsimp only [t28845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54131_ok]
  decide +kernel
def t28844 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28844_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,8,0,2,0,3] [] [] t28844 = true := by
  decide +kernel
def t28843 : CertTree := (.dual 9997 [(123,p 0x172d492eb94730939449c834618830c2),(741,p 0x172d492e992730739439c834518828c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28843_ok : checkTreeNode 12 85 9 [1,6,0,8,5,4,0,0,2,0,3] [] [] t28843 = true := by
  decide +kernel
def t28842 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t28842_ok : checkTreeNode 12 85 9 [1,6,8,0,5,4,0,0,2,0,3] [] [] t28842 = true := by
  decide +kernel
def t28841 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28841_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,0,2,0,3] [8] [] t28841 = true := by
  decide +kernel
def t28840 : CertTree := (.branch false t54126 [(2,t54127),(4,t54128),(7,t54129),(9,t54130)])
theorem t28840_ok : checkTreeNode 12 85 9 [1,7,0,5,0,4,6,0,2,0,3] [] [] t28840 = true := by
  dsimp only [t28840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54126_ok,t54127_ok,t54128_ok,t54129_ok,t54130_ok]
  decide +kernel
def t28839 : CertTree := (.branch false t54121 [(2,t54122),(4,t54123),(6,t54124),(7,t54125)])
theorem t28839_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,0,2,8,3] [] [] t28839 = true := by
  dsimp only [t28839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54121_ok,t54122_ok,t54123_ok,t54124_ok,t54125_ok]
  decide +kernel
def t28838 : CertTree := (.dual 10003 [(1071,p 0x172d4916a41324e61e31482c418820c2),(358,p 0x172d4916a41320e61e31482c418820c2),(357,p 0x2e5a921ce71a2948)] [])
theorem t28838_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,8,2,0,3] [] [] t28838 = true := by
  decide +kernel
def t28837 : CertTree := (.branch false t54116 [(2,t54117),(4,t54118),(7,t54119),(9,t54120)])
theorem t28837_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,8,0,2,0,3] [] [] t28837 = true := by
  dsimp only [t28837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54116_ok,t54117_ok,t54118_ok,t54119_ok,t54120_ok]
  decide +kernel
def t28836 : CertTree := (.dual 9997 [(123,p 0x172d492eb94730939449c834618830c2),(741,p 0x172d492e992730739439c834518828c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28836_ok : checkTreeNode 12 85 9 [1,6,0,5,8,4,0,0,2,0,3] [] [] t28836 = true := by
  decide +kernel
def t28835 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28835_ok : checkTreeNode 12 85 9 [1,6,8,5,0,4,0,0,2,0,3] [] [] t28835 = true := by
  decide +kernel
def t28834 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28834_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,0,2,0,3] [8] [] t28834 = true := by
  decide +kernel
def t14587 : CertTree := (.conflictDup 5 7 8 10)
theorem t14587_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,0,2,7,3] [] [] t14587 = true := by
  decide +kernel
def t14586 : CertTree := (.conflictDup 5 7 7 9)
theorem t14586_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,7,2,0,3] [] [] t14586 = true := by
  decide +kernel
def t14585 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t14585_ok : checkTreeNode 12 85 8 [1,0,0,6,7,4,5,0,2,0,3] [] [] t14585 = true := by
  decide +kernel
def t14584 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14584_ok : checkTreeNode 12 85 8 [1,0,7,6,0,4,5,0,2,0,3] [] [] t14584 = true := by
  decide +kernel
def t14583 : CertTree := (.advance 0 2 t28853)
theorem t14583_ok : checkTreeNode 12 85 8 [1,7,0,6,0,4,5,0,2,0,3] [] [] t14583 = true := by
  dsimp only [t14583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28853_ok]
  decide +kernel
def t14582 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14582_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,0,2,0,3] [7] [] t14582 = true := by
  decide +kernel
def t14581 : CertTree := (.conflictDup 5 7 8 10)
theorem t14581_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,0,2,7,3] [] [] t14581 = true := by
  decide +kernel
def t14580 : CertTree := (.conflictDup 5 7 7 9)
theorem t14580_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,7,2,0,3] [] [] t14580 = true := by
  decide +kernel
def t14579 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14579_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,5,0,2,0,3] [] [] t14579 = true := by
  decide +kernel
def t14578 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14578_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,5,0,2,0,3] [] [] t14578 = true := by
  decide +kernel
def t14577 : CertTree := (.dual 8 [(1,p 0x172d49264a0e25061e68841842082102),(1,p 0xb96a4894207922106)] [])
theorem t14577_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,5,0,2,0,3] [] [] t14577 = true := by
  decide +kernel
def t14576 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14576_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,0,2,0,3] [7] [] t14576 = true := by
  decide +kernel
def t14575 : CertTree := (.branch false t28847 [(2,t28848),(3,t28849),(4,t28850),(7,t28851),(9,t28852)])
theorem t14575_ok : checkTreeNode 12 85 8 [1,6,0,0,0,4,5,0,2,0,3] [] [] t14575 = true := by
  dsimp only [t14575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28847_ok,t28848_ok,t28849_ok,t28850_ok,t28851_ok,t28852_ok]
  decide +kernel
def t14574 : CertTree := (.conflictDup 4 6 8 10)
theorem t14574_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,0,2,7,3] [] [] t14574 = true := by
  decide +kernel
def t14573 : CertTree := (.conflictDup 4 6 7 9)
theorem t14573_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,7,2,0,3] [] [] t14573 = true := by
  decide +kernel
def t14572 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14572_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,7,0,2,0,3] [] [] t14572 = true := by
  decide +kernel
def t14571 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t14571_ok : checkTreeNode 12 85 8 [1,0,6,7,5,4,0,0,2,0,3] [] [] t14571 = true := by
  decide +kernel
def t14570 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t14570_ok : checkTreeNode 12 85 8 [1,7,6,0,5,4,0,0,2,0,3] [] [] t14570 = true := by
  decide +kernel
def t14569 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14569_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,0,2,0,3] [7] [] t14569 = true := by
  decide +kernel
def t14568 : CertTree := (.branch false t28841 [(2,t28842),(3,t28843),(6,t28844),(7,t28845),(9,t28846)])
theorem t14568_ok : checkTreeNode 12 85 8 [1,6,0,0,5,4,0,0,2,0,3] [] [] t14568 = true := by
  dsimp only [t14568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28841_ok,t28842_ok,t28843_ok,t28844_ok,t28845_ok,t28846_ok]
  decide +kernel
def t14567 : CertTree := (.conflictDup 7 9 9 11)
theorem t14567_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,7,2,6,3] [] [] t14567 = true := by
  decide +kernel
def t14566 : CertTree := (.conflictDup 5 7 8 11)
theorem t14566_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,7,0,2,6,3] [] [] t14566 = true := by
  decide +kernel
def t14565 : CertTree := (.conflictDup 4 6 8 11)
theorem t14565_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,0,0,2,6,3] [] [] t14565 = true := by
  decide +kernel
def t14564 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t14564_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,0,0,2,6,3] [] [] t14564 = true := by
  decide +kernel
def t14563 : CertTree := (.conflictDup 0 2 8 10)
theorem t14563_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,0,0,2,6,3] [] [] t14563 = true := by
  decide +kernel
def t14562 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t14562_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,0,2,6,3] [7] [] t14562 = true := by
  decide +kernel
def t14561 : CertTree := (.conflictDup 5 7 9 11)
theorem t14561_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,0,2,7,3] [] [] t14561 = true := by
  decide +kernel
def t14560 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t14560_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,7,2,0,3] [] [] t14560 = true := by
  decide +kernel
def t14559 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t14559_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,6,0,2,0,3] [] [] t14559 = true := by
  decide +kernel
def t14558 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14558_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,6,0,2,0,3] [] [] t14558 = true := by
  decide +kernel
def t14557 : CertTree := (.advance 0 2 t28840)
theorem t14557_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,6,0,2,0,3] [] [] t14557 = true := by
  dsimp only [t14557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28840_ok]
  decide +kernel
def t14556 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14556_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,0,2,0,3] [7] [] t14556 = true := by
  decide +kernel
def t14555 : CertTree := (.branch false t28834 [(2,t28835),(4,t28836),(6,t28837),(7,t28838),(9,t28839)])
theorem t14555_ok : checkTreeNode 12 85 8 [1,6,0,5,0,4,0,0,2,0,3] [] [] t14555 = true := by
  dsimp only [t14555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28834_ok,t28835_ok,t28836_ok,t28837_ok,t28838_ok,t28839_ok]
  decide +kernel
def t6800 : CertTree := (.conflictDup 5 7 9 11)
theorem t6800_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,0,2,6,3] [] [] t6800 = true := by
  decide +kernel
def t6799 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t6799_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,6,2,0,3] [] [] t6799 = true := by
  decide +kernel
def t6798 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6798_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,5,0,2,0,3] [] [] t6798 = true := by
  decide +kernel
def t6797 : CertTree := (.branch false t14582 [(1,t14583),(2,t14584),(4,t14585),(7,t14586),(9,t14587)])
theorem t6797_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,5,0,2,0,3] [] [] t6797 = true := by
  dsimp only [t6797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14582_ok,t14583_ok,t14584_ok,t14585_ok,t14586_ok,t14587_ok]
  decide +kernel
def t6796 : CertTree := (.branch false t14576 [(1,t14577),(3,t14578),(4,t14579),(7,t14580),(9,t14581)])
theorem t6796_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,5,0,2,0,3] [] [] t6796 = true := by
  dsimp only [t6796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14576_ok,t14577_ok,t14578_ok,t14579_ok,t14580_ok,t14581_ok]
  decide +kernel
def t6795 : CertTree := (.advance 0 2 t14575)
theorem t6795_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,5,0,2,0,3] [] [] t6795 = true := by
  dsimp only [t6795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14575_ok]
  decide +kernel
def t6794 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6794_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,0,2,0,3] [6] [] t6794 = true := by
  decide +kernel
def t6793 : CertTree := (.conflictDup 4 6 9 11)
theorem t6793_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,0,2,6,3] [] [] t6793 = true := by
  decide +kernel
def t6792 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482649cc20e51a6922082),(556,p 0x2e5a922d482641cc1ce51a58e1882),(555,p 0x1729491238a1082),(834,p 0xa1082)] [])
theorem t6792_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,6,2,0,3] [] [] t6792 = true := by
  decide +kernel
def t6791 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6791_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,6,0,2,0,3] [] [] t6791 = true := by
  decide +kernel
def t6790 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6790_ok : checkTreeNode 12 85 7 [1,0,0,6,5,4,0,0,2,0,3] [] [] t6790 = true := by
  decide +kernel
def t6789 : CertTree := (.branch false t14569 [(1,t14570),(3,t14571),(6,t14572),(7,t14573),(9,t14574)])
theorem t6789_ok : checkTreeNode 12 85 7 [1,0,6,0,5,4,0,0,2,0,3] [] [] t6789 = true := by
  dsimp only [t6789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14569_ok,t14570_ok,t14571_ok,t14572_ok,t14573_ok,t14574_ok]
  decide +kernel
def t6788 : CertTree := (.advance 0 2 t14568)
theorem t6788_ok : checkTreeNode 12 85 7 [1,6,0,0,5,4,0,0,2,0,3] [] [] t6788 = true := by
  dsimp only [t6788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14568_ok]
  decide +kernel
def t6787 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t6787_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,0,2,0,3] [6] [] t6787 = true := by
  decide +kernel
def t6786 : CertTree := (.branch false t14562 [(1,t14563),(2,t14564),(4,t14565),(6,t14566),(7,t14567)])
theorem t6786_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,0,2,6,3] [] [] t6786 = true := by
  dsimp only [t6786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14562_ok,t14563_ok,t14564_ok,t14565_ok,t14566_ok,t14567_ok]
  decide +kernel
def t6785 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6785_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,6,2,0,3] [] [] t6785 = true := by
  decide +kernel
def t6784 : CertTree := (.branch false t14556 [(1,t14557),(2,t14558),(4,t14559),(7,t14560),(9,t14561)])
theorem t6784_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,6,0,2,0,3] [] [] t6784 = true := by
  dsimp only [t6784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14556_ok,t14557_ok,t14558_ok,t14559_ok,t14560_ok,t14561_ok]
  decide +kernel
def t6783 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6783_ok : checkTreeNode 12 85 7 [1,0,0,5,6,4,0,0,2,0,3] [] [] t6783 = true := by
  decide +kernel
def t6782 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6782_ok : checkTreeNode 12 85 7 [1,0,6,5,0,4,0,0,2,0,3] [] [] t6782 = true := by
  decide +kernel
def t6781 : CertTree := (.advance 0 2 t14555)
theorem t6781_ok : checkTreeNode 12 85 7 [1,6,0,5,0,4,0,0,2,0,3] [] [] t6781 = true := by
  dsimp only [t6781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14555_ok]
  decide +kernel
def t6780 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t6780_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,0,2,0,3] [6] [] t6780 = true := by
  decide +kernel
def t2555 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2555_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,2,0,3] [5] [] t2555 = true := by
  decide +kernel
def t2554 : CertTree := (.dual 2 [(1,p 0x133c739869248a1082)] [])
theorem t2554_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,2,5,3] [] [] t2554 = true := by
  decide +kernel
def t2553 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2553_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,5,2,0,3] [] [] t2553 = true := by
  decide +kernel
def t2552 : CertTree := (.branch false t6794 [(1,t6795),(2,t6796),(3,t6797),(4,t6798),(7,t6799),(9,t6800)])
theorem t2552_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,0,2,0,3] [] [] t2552 = true := by
  dsimp only [t2552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6794_ok,t6795_ok,t6796_ok,t6797_ok,t6798_ok,t6799_ok,t6800_ok]
  decide +kernel
def t2551 : CertTree := (.branch false t6787 [(1,t6788),(2,t6789),(3,t6790),(6,t6791),(7,t6792),(9,t6793)])
theorem t2551_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,0,2,0,3] [] [] t2551 = true := by
  dsimp only [t2551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6787_ok,t6788_ok,t6789_ok,t6790_ok,t6791_ok,t6792_ok,t6793_ok]
  decide +kernel
def t2550 : CertTree := (.branch false t6780 [(1,t6781),(2,t6782),(4,t6783),(6,t6784),(7,t6785),(9,t6786)])
theorem t2550_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,0,2,0,3] [] [] t2550 = true := by
  dsimp only [t2550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6780_ok,t6781_ok,t6782_ok,t6783_ok,t6784_ok,t6785_ok,t6786_ok]
  decide +kernel
end Pure12L85
