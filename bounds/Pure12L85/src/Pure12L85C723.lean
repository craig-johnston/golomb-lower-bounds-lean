import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t9179 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t9179_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,0,0,3,2] [6] [] t9179 = true := by
  decide +kernel
def t9178 : CertTree := (.dual 10002 [(1053,p 0x174d13c62905883109),(526,p 0x113cf3452904883107),(2105,p 0x89e68a5285)] [])
theorem t9178_ok : checkTreeNode 12 85 7 [0,1,0,4,0,0,0,0,6,3,2] [] [] t9178 = true := by
  decide +kernel
def t9177 : CertTree := (.dual 9999 [(333,p 0x2e5a505d344729068a310b),(667,p 0x2e5a504d13c62905883109),(333,p 0x2e5a504513c62904883109),(667,p 0x1e68a5285),(3000,p 0x3)] [])
theorem t9177_ok : checkTreeNode 12 85 7 [0,1,0,4,0,0,0,6,0,3,2] [] [] t9177 = true := by
  decide +kernel
def t9176 : CertTree := (.dual 8 [(1,p 0x2eb9483913c729058a3109),(1,p 0xc6305)] [])
theorem t9176_ok : checkTreeNode 12 85 7 [0,1,0,4,0,0,6,0,0,3,2] [] [] t9176 = true := by
  decide +kernel
end Pure12L85
