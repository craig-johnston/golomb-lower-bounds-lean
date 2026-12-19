import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t129487 : CertTree := (.conflictDup 4 6 7 9)
theorem t129487_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,3,11,2,7] [] [] t129487 = true := by
  decide +kernel
def t129486 : CertTree := (.conflictDup 4 6 6 8)
theorem t129486_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,11,3,0,2,7] [] [] t129486 = true := by
  decide +kernel
def t129485 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129485_ok : checkTreeNode 12 85 12 [1,4,11,10,8,6,0,3,0,2,7] [] [] t129485 = true := by
  decide +kernel
def t129484 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129484_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,3,0,2,7] [11] [] t129484 = true := by
  decide +kernel
def t129483 : CertTree := (.conflictDup 0 3 8 10)
theorem t129483_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,0,3,11,2,7] [] [] t129483 = true := by
  decide +kernel
def t129482 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t129482_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,11,3,0,2,7] [] [] t129482 = true := by
  decide +kernel
def t129481 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129481_ok : checkTreeNode 12 85 12 [1,4,8,11,10,6,0,3,0,2,7] [] [] t129481 = true := by
  decide +kernel
def t129480 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129480_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,0,3,0,2,7] [11] [] t129480 = true := by
  decide +kernel
def t91917 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91917_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,3,10,2,7] [] [] t91917 = true := by
  decide +kernel
def t91916 : CertTree := (.dual 10002 [(526,p 0x2e5a502d2714931134518828c2),(527,p 0x172d2814938d2c418820c2)] [])
theorem t91916_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,10,3,0,2,7] [] [] t91916 = true := by
  decide +kernel
def t91915 : CertTree := (.branch false t129484 [(2,t129485),(6,t129486),(8,t129487)])
theorem t91915_ok : checkTreeNode 12 85 11 [1,4,0,10,8,6,0,3,0,2,7] [] [] t91915 = true := by
  dsimp only [t91915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129484_ok,t129485_ok,t129486_ok,t129487_ok]
  decide +kernel
def t91914 : CertTree := (.conflictDup 1 3 4 6)
theorem t91914_ok : checkTreeNode 12 85 11 [1,4,10,0,8,6,0,3,0,2,7] [] [] t91914 = true := by
  decide +kernel
def t91913 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91913_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,3,0,2,7] [10] [] t91913 = true := by
  decide +kernel
def t91912 : CertTree := (.conflictDup 1 3 8 10)
theorem t91912_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,0,3,10,2,7] [] [] t91912 = true := by
  decide +kernel
def t91911 : CertTree := (.conflictDup 0 3 6 8)
theorem t91911_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,10,3,0,2,7] [] [] t91911 = true := by
  decide +kernel
def t91910 : CertTree := (.branch false t129480 [(3,t129481),(6,t129482),(8,t129483)])
theorem t91910_ok : checkTreeNode 12 85 11 [1,4,8,0,10,6,0,3,0,2,7] [] [] t91910 = true := by
  dsimp only [t91910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129480_ok,t129481_ok,t129482_ok,t129483_ok]
  decide +kernel
def t91909 : CertTree := (.dual 10001 [(526,p 0x172d282641cc3462902946),(527,p 0x172d282241cc3462902946),(526,p 0xb96941120e61a2948),(3158,p 0x739c294a)] [])
theorem t91909_ok : checkTreeNode 12 85 11 [1,4,8,10,0,6,0,3,0,2,7] [] [] t91909 = true := by
  decide +kernel
def t91908 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91908_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,0,3,0,2,7] [10] [] t91908 = true := by
  decide +kernel
def t55482 : CertTree := (.branch false t91913 [(2,t91914),(3,t91915),(6,t91916),(8,t91917)])
theorem t55482_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,3,0,2,7] [] [] t55482 = true := by
  dsimp only [t55482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91913_ok,t91914_ok,t91915_ok,t91916_ok,t91917_ok]
  decide +kernel
def t55481 : CertTree := (.branch false t91908 [(3,t91909),(4,t91910),(6,t91911),(8,t91912)])
theorem t55481_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,3,0,2,7] [] [] t55481 = true := by
  dsimp only [t55481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91908_ok,t91909_ok,t91910_ok,t91911_ok,t91912_ok]
  decide +kernel
def t29687 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29687_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,8,2,7] [] [] t29687 = true := by
  decide +kernel
def t29686 : CertTree := (.dual 9998 [(370,p 0xb96940b49c524c45134518828c2),(741,p 0x5cb4a0524e44d2c418820c2),(370,p 0x2c91c318818c2)] [])
theorem t29686_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,3,0,2,7] [] [] t29686 = true := by
  decide +kernel
def t29685 : CertTree := (.advance 9 11 t55482)
theorem t29685_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,3,0,2,7] [] [] t29685 = true := by
  dsimp only [t29685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55482_ok]
  decide +kernel
def t29684 : CertTree := (.dual 10001 [(323,p 0xb96941728e622414834618830c2),(322,p 0xb96941520e62231482c418820c2),(645,p 0xb96941120e61e314824418820c2)] [])
theorem t29684_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,3,0,2,7] [] [] t29684 = true := by
  decide +kernel
def t29683 : CertTree := (.advance 9 11 t55481)
theorem t29683_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,3,0,2,7] [] [] t29683 = true := by
  dsimp only [t29683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55481_ok]
  decide +kernel
def t29682 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29682_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,0,2,7] [8] [] t29682 = true := by
  decide +kernel
def t15121 : CertTree := (.branch false t29682 [(2,t29683),(3,t29684),(4,t29685),(6,t29686),(8,t29687)])
theorem t15121_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,0,2,7] [] [] t15121 = true := by
  dsimp only [t15121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29682_ok,t29683_ok,t29684_ok,t29685_ok,t29686_ok,t29687_ok]
  decide +kernel
def t15120 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t15120_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,7,2,0] [] [] t15120 = true := by
  decide +kernel
def t15119 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t15119_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,7,3,0,2,0] [] [] t15119 = true := by
  decide +kernel
def t15118 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e610728d2c518820c2),(454,p 0x5cb5a8b96941320e610728d2c518820c2),(455,p 0x5cb5a8b96941320e610728d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t15118_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,0,3,0,2,0] [] [] t15118 = true := by
  decide +kernel
def t15117 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e62231482c518820c2),(454,p 0x5cb5a8b96941320e62231482c518820c2),(455,p 0x5cb5a8b96941320e622314824418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t15117_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,0,3,0,2,0] [] [] t15117 = true := by
  decide +kernel
def t15116 : CertTree := (.dual 20 [(3,p 0x5cb5a8b96941120e61e68841842082102),(1,p 0x172d6a1494911ce61a2108),(1,p 0x2e5ad41ce7162108),(1,p 0xb96b50739c294a)] [])
theorem t15116_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,0,3,0,2,0] [] [] t15116 = true := by
  decide +kernel
def t15115 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t15115_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,0,2,0] [7] [] t15115 = true := by
  decide +kernel
def t7111 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t7111_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,3,6,2,0] [] [] t7111 = true := by
  decide +kernel
def t7110 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t7110_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,3,0,2,0] [] [] t7110 = true := by
  decide +kernel
def t7109 : CertTree := (.branch false t15115 [(2,t15116),(3,t15117),(4,t15118),(6,t15119),(8,t15120),(10,t15121)])
theorem t7109_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,0,3,0,2,0] [] [] t7109 = true := by
  dsimp only [t7109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15115_ok,t15116_ok,t15117_ok,t15118_ok,t15119_ok,t15120_ok,t15121_ok]
  decide +kernel
end Pure12L85
