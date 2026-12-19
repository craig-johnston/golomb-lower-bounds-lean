import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t22766 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22766_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,8,6,4,7] [] [] t22766 = true := by
  decide +kernel
def t22765 : CertTree := (.dual 9998 [(256,p 0x5ca41c89e39482c518828c2),(513,p 0x5ca41c89e314824418820c2),(769,p 0x54941c79a314824418820c2),(2052,p 0x1a294a)] [])
theorem t22765_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,0,6,4,7] [] [] t22765 = true := by
  decide +kernel
def t22764 : CertTree := (.dual 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x5511ce61a314824418820c2),(833,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t22764_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,0,6,4,7] [] [] t22764 = true := by
  decide +kernel
def t22763 : CertTree := (.dual 9 [(1,p 0x5d544731439882c518828c2),(1,p 0x89e318c),(1,p 0x318c)] [])
theorem t22763_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,0,6,4,7] [] [] t22763 = true := by
  decide +kernel
def t22762 : CertTree := (.conflictDup 0 3 9 11)
theorem t22762_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,0,6,4,7] [] [] t22762 = true := by
  decide +kernel
def t22761 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t22761_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,0,6,4,7] [8] [] t22761 = true := by
  decide +kernel
def t11007 : CertTree := (.branch false t22761 [(2,t22762),(4,t22763),(5,t22764),(6,t22765),(7,t22766)])
theorem t11007_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,6,4,7] [] [] t11007 = true := by
  dsimp only [t11007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22761_ok,t22762_ok,t22763_ok,t22764_ok,t22765_ok,t22766_ok]
  decide +kernel
def t11006 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e9a2394834518828c2),(1,p 0x5cb5a85ad22d682689e31482c418820c2),(2,p 0x5cb5a85ad22d682289e314824418820c2),(3,p 0x2e5ad42d692279a29481c318818c2),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t11006_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,7,6,4,0] [] [] t11006 = true := by
  decide +kernel
def t11005 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11005_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,0,6,4,0] [] [] t11005 = true := by
  decide +kernel
def t11004 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t11004_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,0,6,4,0] [] [] t11004 = true := by
  decide +kernel
def t11003 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11003_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,0,6,4,0] [] [] t11003 = true := by
  decide +kernel
def t11002 : CertTree := (.conflictDup 0 3 8 10)
theorem t11002_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,0,6,4,0] [] [] t11002 = true := by
  decide +kernel
def t11001 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae9a2394834518828c2),(1,p 0xb96b50b5a4ba689e31482c418820c2),(2,p 0xb96b50b5a4ba289e314824418820c2),(3,p 0xb96b50b5a48a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t11001_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,6,4,0] [7] [] t11001 = true := by
  decide +kernel
def t4498 : CertTree := (.branch false t11001 [(2,t11002),(4,t11003),(5,t11004),(6,t11005),(7,t11006),(10,t11007)])
theorem t4498_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,6,4,0] [] [] t4498 = true := by
  dsimp only [t4498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11001_ok,t11002_ok,t11003_ok,t11004_ok,t11005_ok,t11006_ok,t11007_ok]
  decide +kernel
end Pure12L85
