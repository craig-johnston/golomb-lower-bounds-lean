import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201795 : CertTree := (.conflictDup 3 6 8 11)
theorem t201795_ok : checkTreeNode 12 85 15 [1,2,0,11,8,5,7,9,14,6,4] [] [] t201795 = true := by
  decide +kernel
def t201794 : CertTree := (.conflictDup 1 3 6 8)
theorem t201794_ok : checkTreeNode 12 85 15 [1,2,14,11,8,5,7,9,0,6,4] [] [] t201794 = true := by
  decide +kernel
def t201793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201793_ok : checkTreeNode 12 85 15 [1,2,0,11,8,5,7,9,0,6,4] [14] [] t201793 = true := by
  decide +kernel
def t201792 : CertTree := (.conflictDup 4 7 8 10)
theorem t201792_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,11,14,6,4] [] [] t201792 = true := by
  decide +kernel
def t201791 : CertTree := (.conflictDup 2 4 5 8)
theorem t201791_ok : checkTreeNode 12 85 15 [1,2,14,9,8,5,7,11,0,6,4] [] [] t201791 = true := by
  decide +kernel
def t201790 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201790_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,11,0,6,4] [14] [] t201790 = true := by
  decide +kernel
def t201789 : CertTree := (.conflictDup 3 6 7 9)
theorem t201789_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,14,9,6,4] [] [] t201789 = true := by
  decide +kernel
def t201788 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t201788_ok : checkTreeNode 12 85 15 [1,2,14,11,7,5,8,0,9,6,4] [] [] t201788 = true := by
  decide +kernel
def t201787 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201787_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,0,9,6,4] [14] [] t201787 = true := by
  decide +kernel
def t201786 : CertTree := (.conflictDup 4 7 8 10)
theorem t201786_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,9,14,6,4] [] [] t201786 = true := by
  decide +kernel
def t201785 : CertTree := (.conflictDup 0 3 6 8)
theorem t201785_ok : checkTreeNode 12 85 15 [1,2,14,11,7,5,8,9,0,6,4] [] [] t201785 = true := by
  decide +kernel
def t201784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201784_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,9,0,6,4] [14] [] t201784 = true := by
  decide +kernel
def t201783 : CertTree := (.conflictDup 5 8 8 11)
theorem t201783_ok : checkTreeNode 12 85 15 [1,2,0,9,7,5,8,11,14,6,4] [] [] t201783 = true := by
  decide +kernel
def t201782 : CertTree := (.conflictDup 1 3 3 5)
theorem t201782_ok : checkTreeNode 12 85 15 [1,2,14,9,7,5,8,11,0,6,4] [] [] t201782 = true := by
  decide +kernel
def t201781 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201781_ok : checkTreeNode 12 85 15 [1,2,0,9,7,5,8,11,0,6,4] [14] [] t201781 = true := by
  decide +kernel
def t187054 : CertTree := (.conflictDup 3 5 6 8)
theorem t187054_ok : checkTreeNode 12 85 14 [1,2,0,9,11,5,7,13,8,6,4] [] [] t187054 = true := by
  decide +kernel
def t187053 : CertTree := (.conflictDup 0 3 4 6)
theorem t187053_ok : checkTreeNode 12 85 14 [1,2,13,9,11,5,7,0,8,6,4] [] [] t187053 = true := by
  decide +kernel
def t187052 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187052_ok : checkTreeNode 12 85 14 [1,2,0,9,11,5,7,0,8,6,4] [13] [] t187052 = true := by
  decide +kernel
def t187051 : CertTree := (.conflictDup 4 7 7 10)
theorem t187051_ok : checkTreeNode 12 85 14 [1,2,0,9,13,5,7,8,11,6,4] [] [] t187051 = true := by
  decide +kernel
def t187050 : CertTree := (.conflictDup 0 4 7 10)
theorem t187050_ok : checkTreeNode 12 85 14 [1,2,13,9,0,5,7,8,11,6,4] [] [] t187050 = true := by
  decide +kernel
def t187049 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187049_ok : checkTreeNode 12 85 14 [1,2,0,9,0,5,7,8,11,6,4] [13] [] t187049 = true := by
  decide +kernel
def t187048 : CertTree := (.branch false t201793 [(2,t201794),(8,t201795)])
theorem t187048_ok : checkTreeNode 12 85 14 [1,2,0,11,8,5,7,9,0,6,4] [] [] t187048 = true := by
  dsimp only [t187048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201793_ok,t201794_ok,t201795_ok]
  decide +kernel
def t187047 : CertTree := (.branch false t201790 [(2,t201791),(8,t201792)])
theorem t187047_ok : checkTreeNode 12 85 14 [1,2,0,9,8,5,7,11,0,6,4] [] [] t187047 = true := by
  dsimp only [t187047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201790_ok,t201791_ok,t201792_ok]
  decide +kernel
def t187046 : CertTree := (.conflictDup 3 6 7 10)
theorem t187046_ok : checkTreeNode 12 85 14 [1,2,0,8,13,5,7,11,9,6,4] [] [] t187046 = true := by
  decide +kernel
def t187045 : CertTree := (.conflictDup 1 3 8 10)
theorem t187045_ok : checkTreeNode 12 85 14 [1,2,13,8,0,5,7,11,9,6,4] [] [] t187045 = true := by
  decide +kernel
def t187044 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187044_ok : checkTreeNode 12 85 14 [1,2,0,8,0,5,7,11,9,6,4] [13] [] t187044 = true := by
  decide +kernel
def t187043 : CertTree := (.conflictDup 5 8 8 11)
theorem t187043_ok : checkTreeNode 12 85 14 [1,2,0,8,9,5,7,11,13,6,4] [] [] t187043 = true := by
  decide +kernel
def t187042 : CertTree := (.conflictDup 1 4 5 8)
theorem t187042_ok : checkTreeNode 12 85 14 [1,2,13,8,9,5,7,11,0,6,4] [] [] t187042 = true := by
  decide +kernel
def t187041 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187041_ok : checkTreeNode 12 85 14 [1,2,0,8,9,5,7,11,0,6,4] [13] [] t187041 = true := by
  decide +kernel
def t187040 : CertTree := (.conflictDup 5 7 8 11)
theorem t187040_ok : checkTreeNode 12 85 14 [1,2,0,9,7,5,13,11,8,6,4] [] [] t187040 = true := by
  decide +kernel
def t187039 : CertTree := (.conflictDup 2 5 7 11)
theorem t187039_ok : checkTreeNode 12 85 14 [1,2,13,9,7,5,0,11,8,6,4] [] [] t187039 = true := by
  decide +kernel
def t187038 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187038_ok : checkTreeNode 12 85 14 [1,2,0,9,7,5,0,11,8,6,4] [13] [] t187038 = true := by
  decide +kernel
def t187037 : CertTree := (.conflictDup 3 6 8 11)
theorem t187037_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,9,8,13,6,4] [] [] t187037 = true := by
  decide +kernel
def t187036 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t187036_ok : checkTreeNode 12 85 14 [1,2,13,11,7,5,9,8,0,6,4] [] [] t187036 = true := by
  decide +kernel
def t187035 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187035_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,9,8,0,6,4] [13] [] t187035 = true := by
  decide +kernel
def t187034 : CertTree := (.branch false t201787 [(2,t201788),(7,t201789)])
theorem t187034_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,8,0,9,6,4] [] [] t187034 = true := by
  dsimp only [t187034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201787_ok,t201788_ok,t201789_ok]
  decide +kernel
def t187033 : CertTree := (.branch false t201784 [(2,t201785),(8,t201786)])
theorem t187033_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,8,9,0,6,4] [] [] t187033 = true := by
  dsimp only [t187033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201784_ok,t201785_ok,t201786_ok]
  decide +kernel
def t187032 : CertTree := (.branch false t201781 [(2,t201782),(8,t201783)])
theorem t187032_ok : checkTreeNode 12 85 14 [1,2,0,9,7,5,8,11,0,6,4] [] [] t187032 = true := by
  dsimp only [t187032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201781_ok,t201782_ok,t201783_ok]
  decide +kernel
def t159002 : CertTree := (.conflictDup 4 6 8 11)
theorem t159002_ok : checkTreeNode 12 85 13 [1,2,0,8,12,5,9,11,7,6,4] [] [] t159002 = true := by
  decide +kernel
def t159001 : CertTree := (.conflictDup 2 4 6 8)
theorem t159001_ok : checkTreeNode 12 85 13 [1,2,12,8,0,5,9,11,7,6,4] [] [] t159001 = true := by
  decide +kernel
def t159000 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159000_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,9,11,7,6,4] [12] [] t159000 = true := by
  decide +kernel
def t158999 : CertTree := (.conflictDup 4 7 7 10)
theorem t158999_ok : checkTreeNode 12 85 13 [1,2,0,8,11,5,9,12,7,6,4] [] [] t158999 = true := by
  decide +kernel
def t158998 : CertTree := (.conflictDup 1 3 5 7)
theorem t158998_ok : checkTreeNode 12 85 13 [1,2,12,8,11,5,9,0,7,6,4] [] [] t158998 = true := by
  decide +kernel
def t158997 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158997_ok : checkTreeNode 12 85 13 [1,2,0,8,11,5,9,0,7,6,4] [12] [] t158997 = true := by
  decide +kernel
def t158996 : CertTree := (.conflictDup 3 5 8 11)
theorem t158996_ok : checkTreeNode 12 85 13 [1,2,0,9,12,5,8,7,11,6,4] [] [] t158996 = true := by
  decide +kernel
def t158995 : CertTree := (.conflictDup 2 4 8 11)
theorem t158995_ok : checkTreeNode 12 85 13 [1,2,12,9,0,5,8,7,11,6,4] [] [] t158995 = true := by
  decide +kernel
def t158994 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158994_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,8,7,11,6,4] [12] [] t158994 = true := by
  decide +kernel
def t158993 : CertTree := (.conflictDup 4 7 8 11)
theorem t158993_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,9,7,12,6,4] [] [] t158993 = true := by
  decide +kernel
def t158992 : CertTree := (.conflictDup 1 3 5 7)
theorem t158992_ok : checkTreeNode 12 85 13 [1,2,12,11,8,5,9,7,0,6,4] [] [] t158992 = true := by
  decide +kernel
def t158991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158991_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,9,7,0,6,4] [12] [] t158991 = true := by
  decide +kernel
def t158990 : CertTree := (.conflictDup 3 6 8 11)
theorem t158990_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,11,7,12,6,4] [] [] t158990 = true := by
  decide +kernel
def t158989 : CertTree := (.conflictDup 1 4 5 8)
theorem t158989_ok : checkTreeNode 12 85 13 [1,2,12,9,8,5,11,7,0,6,4] [] [] t158989 = true := by
  decide +kernel
def t158988 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158988_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,11,7,0,6,4] [12] [] t158988 = true := by
  decide +kernel
def t158987 : CertTree := (.conflictDup 3 6 8 11)
theorem t158987_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,11,7,12,6,4] [] [] t158987 = true := by
  decide +kernel
def t158986 : CertTree := (.conflictDup 0 4 5 8)
theorem t158986_ok : checkTreeNode 12 85 13 [1,2,12,8,9,5,11,7,0,6,4] [] [] t158986 = true := by
  decide +kernel
def t158985 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158985_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,11,7,0,6,4] [12] [] t158985 = true := by
  decide +kernel
def t158984 : CertTree := (.branch false t187052 [(2,t187053),(7,t187054)])
theorem t158984_ok : checkTreeNode 12 85 13 [1,2,0,9,11,5,7,0,8,6,4] [] [] t158984 = true := by
  dsimp only [t158984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187052_ok,t187053_ok,t187054_ok]
  decide +kernel
def t158983 : CertTree := (.branch false t187049 [(2,t187050),(4,t187051)])
theorem t158983_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,7,8,11,6,4] [] [] t158983 = true := by
  dsimp only [t158983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187049_ok,t187050_ok,t187051_ok]
  decide +kernel
def t158982 : CertTree := (.advance 4 6 t187048)
theorem t158982_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,7,9,0,6,4] [] [] t158982 = true := by
  dsimp only [t158982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187048_ok]
  decide +kernel
def t158981 : CertTree := (.advance 4 6 t187047)
theorem t158981_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,7,11,0,6,4] [] [] t158981 = true := by
  dsimp only [t158981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187047_ok]
  decide +kernel
def t158980 : CertTree := (.branch false t187044 [(2,t187045),(4,t187046)])
theorem t158980_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,7,11,9,6,4] [] [] t158980 = true := by
  dsimp only [t158980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187044_ok,t187045_ok,t187046_ok]
  decide +kernel
def t158979 : CertTree := (.branch false t187041 [(2,t187042),(8,t187043)])
theorem t158979_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,7,11,0,6,4] [] [] t158979 = true := by
  dsimp only [t158979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187041_ok,t187042_ok,t187043_ok]
  decide +kernel
def t158978 : CertTree := (.branch false t187038 [(2,t187039),(6,t187040)])
theorem t158978_ok : checkTreeNode 12 85 13 [1,2,0,9,7,5,0,11,8,6,4] [] [] t158978 = true := by
  dsimp only [t158978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187038_ok,t187039_ok,t187040_ok]
  decide +kernel
def t158977 : CertTree := (.branch false t187035 [(2,t187036),(8,t187037)])
theorem t158977_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,9,8,0,6,4] [] [] t158977 = true := by
  dsimp only [t158977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187035_ok,t187036_ok,t187037_ok]
  decide +kernel
def t158976 : CertTree := (.advance 5 7 t187034)
theorem t158976_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,8,0,9,6,4] [] [] t158976 = true := by
  dsimp only [t158976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187034_ok]
  decide +kernel
def t158975 : CertTree := (.advance 5 7 t187033)
theorem t158975_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,8,9,0,6,4] [] [] t158975 = true := by
  dsimp only [t158975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187033_ok]
  decide +kernel
def t158974 : CertTree := (.advance 5 7 t187032)
theorem t158974_ok : checkTreeNode 12 85 13 [1,2,0,9,7,5,8,11,0,6,4] [] [] t158974 = true := by
  dsimp only [t158974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187032_ok]
  decide +kernel
def t119968 : CertTree := (.conflictDup 4 7 7 11)
theorem t119968_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,11,8,7,6,4] [] [] t119968 = true := by
  decide +kernel
def t119967 : CertTree := (.conflictDup 3 6 7 11)
theorem t119967_ok : checkTreeNode 12 85 12 [1,2,0,11,9,5,0,8,7,6,4] [] [] t119967 = true := by
  decide +kernel
def t119966 : CertTree := (.conflictDup 1 3 8 10)
theorem t119966_ok : checkTreeNode 12 85 12 [1,2,11,0,9,5,0,8,7,6,4] [] [] t119966 = true := by
  decide +kernel
def t119965 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119965_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,0,8,7,6,4] [11] [] t119965 = true := by
  decide +kernel
def t119964 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119964_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,11,8,7,6,4] [] [] t119964 = true := by
  decide +kernel
def t119963 : CertTree := (.conflictDup 3 6 7 11)
theorem t119963_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,0,8,7,6,4] [] [] t119963 = true := by
  decide +kernel
def t119962 : CertTree := (.conflictDup 1 3 8 10)
theorem t119962_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,0,8,7,6,4] [] [] t119962 = true := by
  decide +kernel
def t119961 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119961_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,0,8,7,6,4] [11] [] t119961 = true := by
  decide +kernel
def t119960 : CertTree := (.conflictDup 5 7 7 9)
theorem t119960_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,11,9,7,6,4] [] [] t119960 = true := by
  decide +kernel
def t119959 : CertTree := (.conflictDup 4 6 7 9)
theorem t119959_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,0,9,7,6,4] [] [] t119959 = true := by
  decide +kernel
def t119958 : CertTree := (.conflictDup 1 3 8 10)
theorem t119958_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,0,9,7,6,4] [] [] t119958 = true := by
  decide +kernel
def t119957 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119957_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,0,9,7,6,4] [11] [] t119957 = true := by
  decide +kernel
def t119956 : CertTree := (.branch false t159000 [(2,t159001),(4,t159002)])
theorem t119956_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,11,7,6,4] [] [] t119956 = true := by
  dsimp only [t119956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159000_ok,t159001_ok,t159002_ok]
  decide +kernel
def t119955 : CertTree := (.branch false t158997 [(2,t158998),(7,t158999)])
theorem t119955_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,9,0,7,6,4] [] [] t119955 = true := by
  dsimp only [t119955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158997_ok,t158998_ok,t158999_ok]
  decide +kernel
def t119954 : CertTree := (.conflictDup 1 3 8 10)
theorem t119954_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,9,0,7,6,4] [] [] t119954 = true := by
  decide +kernel
def t119953 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119953_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,0,7,6,4] [11] [] t119953 = true := by
  decide +kernel
def t119952 : CertTree := (.conflictDup 6 8 8 11)
theorem t119952_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,11,7,8,6,4] [] [] t119952 = true := by
  decide +kernel
def t119951 : CertTree := (.conflictDup 3 6 7 11)
theorem t119951_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,0,7,8,6,4] [] [] t119951 = true := by
  decide +kernel
def t119950 : CertTree := (.conflictDup 0 3 8 10)
theorem t119950_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,0,7,8,6,4] [] [] t119950 = true := by
  decide +kernel
def t119949 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119949_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,0,7,8,6,4] [11] [] t119949 = true := by
  decide +kernel
def t119948 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t119948_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,8,7,11,6,4] [] [] t119948 = true := by
  decide +kernel
def t119947 : CertTree := (.conflictDup 3 5 5 8)
theorem t119947_ok : checkTreeNode 12 85 12 [1,2,0,11,9,5,8,7,0,6,4] [] [] t119947 = true := by
  decide +kernel
def t119946 : CertTree := (.conflictDup 1 3 5 7)
theorem t119946_ok : checkTreeNode 12 85 12 [1,2,11,0,9,5,8,7,0,6,4] [] [] t119946 = true := by
  decide +kernel
def t119945 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119945_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,8,7,0,6,4] [11] [] t119945 = true := by
  decide +kernel
def t119944 : CertTree := (.branch false t158994 [(2,t158995),(4,t158996)])
theorem t119944_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,7,11,6,4] [] [] t119944 = true := by
  dsimp only [t119944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158994_ok,t158995_ok,t158996_ok]
  decide +kernel
def t119943 : CertTree := (.conflictDup 3 5 5 8)
theorem t119943_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,8,7,0,6,4] [] [] t119943 = true := by
  decide +kernel
def t119942 : CertTree := (.conflictDup 2 4 5 8)
theorem t119942_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,8,7,0,6,4] [] [] t119942 = true := by
  decide +kernel
def t119941 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119941_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,7,0,6,4] [11] [] t119941 = true := by
  decide +kernel
def t119940 : CertTree := (.conflictDup 5 7 7 9)
theorem t119940_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,11,7,9,6,4] [] [] t119940 = true := by
  decide +kernel
def t119939 : CertTree := (.conflictDup 3 5 8 11)
theorem t119939_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,0,7,9,6,4] [] [] t119939 = true := by
  decide +kernel
def t119938 : CertTree := (.conflictDup 1 3 4 6)
theorem t119938_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,0,7,9,6,4] [] [] t119938 = true := by
  decide +kernel
def t119937 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119937_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,0,7,9,6,4] [11] [] t119937 = true := by
  decide +kernel
def t119936 : CertTree := (.conflictDup 5 8 8 11)
theorem t119936_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,9,7,11,6,4] [] [] t119936 = true := by
  decide +kernel
def t119935 : CertTree := (.branch false t158991 [(2,t158992),(8,t158993)])
theorem t119935_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,9,7,0,6,4] [] [] t119935 = true := by
  dsimp only [t119935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158991_ok,t158992_ok,t158993_ok]
  decide +kernel
def t119934 : CertTree := (.conflictDup 0 3 5 7)
theorem t119934_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,9,7,0,6,4] [] [] t119934 = true := by
  decide +kernel
def t119933 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119933_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,9,7,0,6,4] [11] [] t119933 = true := by
  decide +kernel
def t119932 : CertTree := (.conflictDup 3 5 8 10)
theorem t119932_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,0,7,11,6,4] [] [] t119932 = true := by
  decide +kernel
def t119931 : CertTree := (.branch false t158988 [(2,t158989),(8,t158990)])
theorem t119931_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,11,7,0,6,4] [] [] t119931 = true := by
  dsimp only [t119931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158988_ok,t158989_ok,t158990_ok]
  decide +kernel
def t119930 : CertTree := (.conflictDup 1 3 4 6)
theorem t119930_ok : checkTreeNode 12 85 12 [1,2,11,9,8,5,0,7,0,6,4] [] [] t119930 = true := by
  decide +kernel
def t119929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119929_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,0,7,0,6,4] [11] [] t119929 = true := by
  decide +kernel
def t119928 : CertTree := (.conflictDup 5 7 7 9)
theorem t119928_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,11,7,9,6,4] [] [] t119928 = true := by
  decide +kernel
def t119927 : CertTree := (.conflictDup 3 5 8 11)
theorem t119927_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,0,7,9,6,4] [] [] t119927 = true := by
  decide +kernel
def t119926 : CertTree := (.conflictDup 2 4 8 11)
theorem t119926_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,0,7,9,6,4] [] [] t119926 = true := by
  decide +kernel
def t119925 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119925_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,0,7,9,6,4] [11] [] t119925 = true := by
  decide +kernel
def t119924 : CertTree := (.conflictDup 5 8 8 11)
theorem t119924_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,7,11,6,4] [] [] t119924 = true := by
  decide +kernel
def t119923 : CertTree := (.conflictDup 4 6 6 8)
theorem t119923_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,9,7,0,6,4] [] [] t119923 = true := by
  decide +kernel
def t119922 : CertTree := (.conflictDup 1 4 5 8)
theorem t119922_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,9,7,0,6,4] [] [] t119922 = true := by
  decide +kernel
def t119921 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119921_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,7,0,6,4] [11] [] t119921 = true := by
  decide +kernel
def t119920 : CertTree := (.conflictDup 3 5 8 10)
theorem t119920_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,0,7,11,6,4] [] [] t119920 = true := by
  decide +kernel
def t119919 : CertTree := (.branch false t158985 [(2,t158986),(8,t158987)])
theorem t119919_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,11,7,0,6,4] [] [] t119919 = true := by
  dsimp only [t119919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158985_ok,t158986_ok,t158987_ok]
  decide +kernel
def t119918 : CertTree := (.conflictDup 0 3 4 6)
theorem t119918_ok : checkTreeNode 12 85 12 [1,2,11,8,9,5,0,7,0,6,4] [] [] t119918 = true := by
  decide +kernel
def t119917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119917_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,0,7,0,6,4] [11] [] t119917 = true := by
  decide +kernel
def t119916 : CertTree := (.conflictDup 6 8 8 11)
theorem t119916_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,11,8,6,4] [] [] t119916 = true := by
  decide +kernel
def t119915 : CertTree := (.advance 5 7 t158984)
theorem t119915_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,7,0,8,6,4] [] [] t119915 = true := by
  dsimp only [t119915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158984_ok]
  decide +kernel
def t119914 : CertTree := (.conflictDup 0 3 8 10)
theorem t119914_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,7,0,8,6,4] [] [] t119914 = true := by
  decide +kernel
def t119913 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119913_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,0,8,6,4] [11] [] t119913 = true := by
  decide +kernel
def t119912 : CertTree := (.conflictDup 4 7 8 11)
theorem t119912_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,7,8,11,6,4] [] [] t119912 = true := by
  decide +kernel
def t119911 : CertTree := (.conflictDup 3 5 5 8)
theorem t119911_ok : checkTreeNode 12 85 12 [1,2,0,11,9,5,7,8,0,6,4] [] [] t119911 = true := by
  decide +kernel
def t119910 : CertTree := (.conflictDup 0 3 4 6)
theorem t119910_ok : checkTreeNode 12 85 12 [1,2,11,0,9,5,7,8,0,6,4] [] [] t119910 = true := by
  decide +kernel
def t119909 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119909_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,7,8,0,6,4] [11] [] t119909 = true := by
  decide +kernel
def t119908 : CertTree := (.advance 5 7 t158983)
theorem t119908_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,8,11,6,4] [] [] t119908 = true := by
  dsimp only [t119908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158983_ok]
  decide +kernel
def t119907 : CertTree := (.conflictDup 3 5 5 8)
theorem t119907_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,7,8,0,6,4] [] [] t119907 = true := by
  decide +kernel
def t119906 : CertTree := (.conflictDup 2 4 5 8)
theorem t119906_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,7,8,0,6,4] [] [] t119906 = true := by
  decide +kernel
def t119905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119905_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,8,0,6,4] [11] [] t119905 = true := by
  decide +kernel
def t119904 : CertTree := (.conflictDup 4 7 7 9)
theorem t119904_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,11,9,6,4] [] [] t119904 = true := by
  decide +kernel
def t119903 : CertTree := (.conflictDup 3 5 8 11)
theorem t119903_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,7,0,9,6,4] [] [] t119903 = true := by
  decide +kernel
def t119902 : CertTree := (.conflictDup 1 3 4 6)
theorem t119902_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,7,0,9,6,4] [] [] t119902 = true := by
  decide +kernel
def t119901 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t119901_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,0,9,6,4] [11] [] t119901 = true := by
  decide +kernel
def t119900 : CertTree := (.conflictDup 5 8 8 11)
theorem t119900_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,9,11,6,4] [] [] t119900 = true := by
  decide +kernel
def t119899 : CertTree := (.advance 5 7 t158982)
theorem t119899_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,7,9,0,6,4] [] [] t119899 = true := by
  dsimp only [t119899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158982_ok]
  decide +kernel
def t119898 : CertTree := (.conflictDup 1 3 4 6)
theorem t119898_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,7,9,0,6,4] [] [] t119898 = true := by
  decide +kernel
def t119897 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119897_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,9,0,6,4] [11] [] t119897 = true := by
  decide +kernel
def t119896 : CertTree := (.conflictDup 3 5 8 10)
theorem t119896_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,0,11,6,4] [] [] t119896 = true := by
  decide +kernel
def t119895 : CertTree := (.advance 5 7 t158981)
theorem t119895_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,11,0,6,4] [] [] t119895 = true := by
  dsimp only [t119895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158981_ok]
  decide +kernel
def t119894 : CertTree := (.conflictDup 2 4 4 7)
theorem t119894_ok : checkTreeNode 12 85 12 [1,2,11,9,8,5,7,0,0,6,4] [] [] t119894 = true := by
  decide +kernel
def t119893 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119893_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,0,0,6,4] [11] [] t119893 = true := by
  decide +kernel
def t119892 : CertTree := (.advance 5 7 t158980)
theorem t119892_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,11,9,6,4] [] [] t119892 = true := by
  dsimp only [t119892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158980_ok]
  decide +kernel
def t119891 : CertTree := (.conflictDup 3 5 8 11)
theorem t119891_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,7,0,9,6,4] [] [] t119891 = true := by
  decide +kernel
def t119890 : CertTree := (.conflictDup 2 4 8 11)
theorem t119890_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,7,0,9,6,4] [] [] t119890 = true := by
  decide +kernel
def t119889 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119889_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,0,9,6,4] [11] [] t119889 = true := by
  decide +kernel
def t119888 : CertTree := (.conflictDup 5 8 8 11)
theorem t119888_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,9,11,6,4] [] [] t119888 = true := by
  decide +kernel
def t119887 : CertTree := (.conflictDup 4 6 6 8)
theorem t119887_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,7,9,0,6,4] [] [] t119887 = true := by
  decide +kernel
def t119886 : CertTree := (.conflictDup 1 4 5 8)
theorem t119886_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,7,9,0,6,4] [] [] t119886 = true := by
  decide +kernel
def t119885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119885_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,9,0,6,4] [11] [] t119885 = true := by
  decide +kernel
def t119884 : CertTree := (.conflictDup 4 7 8 11)
theorem t119884_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,0,11,6,4] [] [] t119884 = true := by
  decide +kernel
def t119883 : CertTree := (.advance 5 7 t158979)
theorem t119883_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,11,0,6,4] [] [] t119883 = true := by
  dsimp only [t119883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158979_ok]
  decide +kernel
def t119882 : CertTree := (.conflictDup 1 4 4 7)
theorem t119882_ok : checkTreeNode 12 85 12 [1,2,11,8,9,5,7,0,0,6,4] [] [] t119882 = true := by
  decide +kernel
def t119881 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119881_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,0,0,6,4] [11] [] t119881 = true := by
  decide +kernel
def t119880 : CertTree := (.conflictDup 4 7 7 10)
theorem t119880_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,11,9,8,6,4] [] [] t119880 = true := by
  decide +kernel
def t119879 : CertTree := (.conflictDup 3 5 8 11)
theorem t119879_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,0,9,8,6,4] [] [] t119879 = true := by
  decide +kernel
def t119878 : CertTree := (.conflictDup 0 3 8 10)
theorem t119878_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,0,9,8,6,4] [] [] t119878 = true := by
  decide +kernel
def t119877 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119877_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,0,9,8,6,4] [11] [] t119877 = true := by
  decide +kernel
def t119876 : CertTree := (.advance 4 6 t158978)
theorem t119876_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,11,8,6,4] [] [] t119876 = true := by
  dsimp only [t119876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158978_ok]
  decide +kernel
def t119875 : CertTree := (.conflictDup 3 5 5 7)
theorem t119875_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,11,0,8,6,4] [] [] t119875 = true := by
  decide +kernel
def t119874 : CertTree := (.conflictDup 0 3 8 10)
theorem t119874_ok : checkTreeNode 12 85 12 [1,2,11,9,7,5,0,0,8,6,4] [] [] t119874 = true := by
  decide +kernel
def t119873 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t119873_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,0,8,6,4] [11] [] t119873 = true := by
  decide +kernel
def t119872 : CertTree := (.conflictDup 6 8 8 11)
theorem t119872_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,11,8,9,6,4] [] [] t119872 = true := by
  decide +kernel
def t119871 : CertTree := (.conflictDup 3 6 7 10)
theorem t119871_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,0,8,9,6,4] [] [] t119871 = true := by
  decide +kernel
def t119870 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t119870_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,0,8,9,6,4] [] [] t119870 = true := by
  decide +kernel
def t119869 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119869_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,0,8,9,6,4] [11] [] t119869 = true := by
  decide +kernel
def t119868 : CertTree := (.conflictDup 4 7 8 11)
theorem t119868_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,9,8,11,6,4] [] [] t119868 = true := by
  decide +kernel
def t119867 : CertTree := (.advance 4 6 t158977)
theorem t119867_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,9,8,0,6,4] [] [] t119867 = true := by
  dsimp only [t119867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158977_ok]
  decide +kernel
def t119866 : CertTree := (.conflictDup 0 3 5 7)
theorem t119866_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,9,8,0,6,4] [] [] t119866 = true := by
  decide +kernel
def t119865 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119865_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,9,8,0,6,4] [11] [] t119865 = true := by
  decide +kernel
def t119864 : CertTree := (.conflictDup 3 6 8 11)
theorem t119864_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,8,11,6,4] [] [] t119864 = true := by
  decide +kernel
def t119863 : CertTree := (.conflictDup 3 5 5 7)
theorem t119863_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,11,8,0,6,4] [] [] t119863 = true := by
  decide +kernel
def t119862 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t119862_ok : checkTreeNode 12 85 12 [1,2,11,9,7,5,0,8,0,6,4] [] [] t119862 = true := by
  decide +kernel
def t119861 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119861_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,8,0,6,4] [11] [] t119861 = true := by
  decide +kernel
def t119860 : CertTree := (.conflictDup 6 8 8 11)
theorem t119860_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,11,9,6,4] [] [] t119860 = true := by
  decide +kernel
def t119859 : CertTree := (.advance 4 6 t158976)
theorem t119859_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,8,0,9,6,4] [] [] t119859 = true := by
  dsimp only [t119859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158976_ok]
  decide +kernel
def t119858 : CertTree := (.conflictDup 1 3 5 7)
theorem t119858_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,8,0,9,6,4] [] [] t119858 = true := by
  decide +kernel
def t119857 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t119857_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,0,9,6,4] [11] [] t119857 = true := by
  decide +kernel
def t119856 : CertTree := (.conflictDup 6 8 8 10)
theorem t119856_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,9,11,6,4] [] [] t119856 = true := by
  decide +kernel
def t119855 : CertTree := (.advance 4 6 t158975)
theorem t119855_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,8,9,0,6,4] [] [] t119855 = true := by
  dsimp only [t119855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158975_ok]
  decide +kernel
def t119854 : CertTree := (.conflictDup 1 3 5 7)
theorem t119854_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,8,9,0,6,4] [] [] t119854 = true := by
  decide +kernel
def t119853 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119853_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,9,0,6,4] [11] [] t119853 = true := by
  decide +kernel
def t119852 : CertTree := (.conflictDup 3 6 8 11)
theorem t119852_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,0,11,6,4] [] [] t119852 = true := by
  decide +kernel
def t119851 : CertTree := (.advance 4 6 t158974)
theorem t119851_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,11,0,6,4] [] [] t119851 = true := by
  dsimp only [t119851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158974_ok]
  decide +kernel
def t119850 : CertTree := (.conflictDup 1 3 5 7)
theorem t119850_ok : checkTreeNode 12 85 12 [1,2,11,9,7,5,8,0,0,6,4] [] [] t119850 = true := by
  decide +kernel
def t119849 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119849_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,0,0,6,4] [11] [] t119849 = true := by
  decide +kernel
def t119848 : CertTree := (.conflictDup 3 6 7 9)
theorem t119848_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,9,11,6,4] [] [] t119848 = true := by
  decide +kernel
def t119847 : CertTree := (.conflictDup 3 6 6 8)
theorem t119847_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,11,9,0,6,4] [] [] t119847 = true := by
  decide +kernel
def t119846 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t119846_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,0,9,0,6,4] [] [] t119846 = true := by
  decide +kernel
def t119845 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119845_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,9,0,6,4] [11] [] t119845 = true := by
  decide +kernel
def t119844 : CertTree := (.conflictDup 4 7 8 11)
theorem t119844_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,0,11,6,4] [] [] t119844 = true := by
  decide +kernel
def t119843 : CertTree := (.conflictDup 3 6 6 8)
theorem t119843_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,11,0,6,4] [] [] t119843 = true := by
  decide +kernel
def t119842 : CertTree := (.conflictDup 0 3 5 7)
theorem t119842_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,9,0,0,6,4] [] [] t119842 = true := by
  decide +kernel
def t119841 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119841_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,0,0,6,4] [11] [] t119841 = true := by
  decide +kernel
def t82395 : CertTree := (.branch false t119965 [(2,t119966),(3,t119967),(6,t119968)])
theorem t82395_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,0,8,7,6,4] [] [] t82395 = true := by
  dsimp only [t82395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119965_ok,t119966_ok,t119967_ok,t119968_ok]
  decide +kernel
def t82394 : CertTree := (.branch false t119961 [(2,t119962),(4,t119963),(6,t119964)])
theorem t82394_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,8,7,6,4] [] [] t82394 = true := by
  dsimp only [t82394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119961_ok,t119962_ok,t119963_ok,t119964_ok]
  decide +kernel
def t82393 : CertTree := (.branch false t119957 [(2,t119958),(4,t119959),(6,t119960)])
theorem t82393_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,0,9,7,6,4] [] [] t82393 = true := by
  dsimp only [t82393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119957_ok,t119958_ok,t119959_ok,t119960_ok]
  decide +kernel
def t82392 : CertTree := (.branch false t119953 [(2,t119954),(4,t119955),(7,t119956)])
theorem t82392_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,0,7,6,4] [] [] t82392 = true := by
  dsimp only [t82392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119953_ok,t119954_ok,t119955_ok,t119956_ok]
  decide +kernel
def t82391 : CertTree := (.branch false t119949 [(2,t119950),(4,t119951),(6,t119952)])
theorem t82391_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,7,8,6,4] [] [] t82391 = true := by
  dsimp only [t82391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119949_ok,t119950_ok,t119951_ok,t119952_ok]
  decide +kernel
def t82390 : CertTree := (.branch false t119945 [(2,t119946),(3,t119947),(8,t119948)])
theorem t82390_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,8,7,0,6,4] [] [] t82390 = true := by
  dsimp only [t82390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119945_ok,t119946_ok,t119947_ok,t119948_ok]
  decide +kernel
def t82389 : CertTree := (.branch false t119941 [(2,t119942),(4,t119943),(8,t119944)])
theorem t82389_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,7,0,6,4] [] [] t82389 = true := by
  dsimp only [t82389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119941_ok,t119942_ok,t119943_ok,t119944_ok]
  decide +kernel
def t82388 : CertTree := (.branch false t119937 [(2,t119938),(3,t119939),(6,t119940)])
theorem t82388_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,0,7,9,6,4] [] [] t82388 = true := by
  dsimp only [t82388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119937_ok,t119938_ok,t119939_ok,t119940_ok]
  decide +kernel
def t82387 : CertTree := (.branch false t119933 [(2,t119934),(3,t119935),(8,t119936)])
theorem t82387_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,9,7,0,6,4] [] [] t82387 = true := by
  dsimp only [t82387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119933_ok,t119934_ok,t119935_ok,t119936_ok]
  decide +kernel
def t82386 : CertTree := (.branch false t119929 [(2,t119930),(6,t119931),(8,t119932)])
theorem t82386_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,7,0,6,4] [] [] t82386 = true := by
  dsimp only [t82386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119929_ok,t119930_ok,t119931_ok,t119932_ok]
  decide +kernel
def t82385 : CertTree := (.branch false t119925 [(2,t119926),(4,t119927),(6,t119928)])
theorem t82385_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,0,7,9,6,4] [] [] t82385 = true := by
  dsimp only [t82385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119925_ok,t119926_ok,t119927_ok,t119928_ok]
  decide +kernel
def t82384 : CertTree := (.branch false t119921 [(2,t119922),(4,t119923),(8,t119924)])
theorem t82384_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,7,0,6,4] [] [] t82384 = true := by
  dsimp only [t82384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119921_ok,t119922_ok,t119923_ok,t119924_ok]
  decide +kernel
def t82383 : CertTree := (.branch false t119917 [(2,t119918),(6,t119919),(8,t119920)])
theorem t82383_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,7,0,6,4] [] [] t82383 = true := by
  dsimp only [t82383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119917_ok,t119918_ok,t119919_ok,t119920_ok]
  decide +kernel
def t82382 : CertTree := (.branch false t119913 [(2,t119914),(4,t119915),(7,t119916)])
theorem t82382_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,7,0,8,6,4] [] [] t82382 = true := by
  dsimp only [t82382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119913_ok,t119914_ok,t119915_ok,t119916_ok]
  decide +kernel
def t82381 : CertTree := (.branch false t119909 [(2,t119910),(3,t119911),(8,t119912)])
theorem t82381_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,7,8,0,6,4] [] [] t82381 = true := by
  dsimp only [t82381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119909_ok,t119910_ok,t119911_ok,t119912_ok]
  decide +kernel
def t82380 : CertTree := (.branch false t119905 [(2,t119906),(4,t119907),(8,t119908)])
theorem t82380_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,7,8,0,6,4] [] [] t82380 = true := by
  dsimp only [t82380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119905_ok,t119906_ok,t119907_ok,t119908_ok]
  decide +kernel
def t82379 : CertTree := (.branch false t119901 [(2,t119902),(3,t119903),(7,t119904)])
theorem t82379_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,7,0,9,6,4] [] [] t82379 = true := by
  dsimp only [t82379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119901_ok,t119902_ok,t119903_ok,t119904_ok]
  decide +kernel
def t82378 : CertTree := (.branch false t119897 [(2,t119898),(3,t119899),(8,t119900)])
theorem t82378_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,7,9,0,6,4] [] [] t82378 = true := by
  dsimp only [t82378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119897_ok,t119898_ok,t119899_ok,t119900_ok]
  decide +kernel
def t82377 : CertTree := (.branch false t119893 [(2,t119894),(7,t119895),(8,t119896)])
theorem t82377_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,7,0,0,6,4] [] [] t82377 = true := by
  dsimp only [t82377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119893_ok,t119894_ok,t119895_ok,t119896_ok]
  decide +kernel
def t82376 : CertTree := (.branch false t119889 [(2,t119890),(4,t119891),(7,t119892)])
theorem t82376_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,0,9,6,4] [] [] t82376 = true := by
  dsimp only [t82376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119889_ok,t119890_ok,t119891_ok,t119892_ok]
  decide +kernel
def t82375 : CertTree := (.branch false t119885 [(2,t119886),(4,t119887),(8,t119888)])
theorem t82375_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,9,0,6,4] [] [] t82375 = true := by
  dsimp only [t82375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119885_ok,t119886_ok,t119887_ok,t119888_ok]
  decide +kernel
def t82374 : CertTree := (.branch false t119881 [(2,t119882),(7,t119883),(8,t119884)])
theorem t82374_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,7,0,0,6,4] [] [] t82374 = true := by
  dsimp only [t82374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119881_ok,t119882_ok,t119883_ok,t119884_ok]
  decide +kernel
def t82373 : CertTree := (.branch false t119877 [(2,t119878),(3,t119879),(6,t119880)])
theorem t82373_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,9,8,6,4] [] [] t82373 = true := by
  dsimp only [t82373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119877_ok,t119878_ok,t119879_ok,t119880_ok]
  decide +kernel
def t82372 : CertTree := (.branch false t119873 [(2,t119874),(6,t119875),(7,t119876)])
theorem t82372_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,0,8,6,4] [] [] t82372 = true := by
  dsimp only [t82372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119873_ok,t119874_ok,t119875_ok,t119876_ok]
  decide +kernel
def t82371 : CertTree := (.branch false t119869 [(2,t119870),(3,t119871),(6,t119872)])
theorem t82371_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,8,9,6,4] [] [] t82371 = true := by
  dsimp only [t82371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119869_ok,t119870_ok,t119871_ok,t119872_ok]
  decide +kernel
def t82370 : CertTree := (.branch false t119865 [(2,t119866),(3,t119867),(8,t119868)])
theorem t82370_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,9,8,0,6,4] [] [] t82370 = true := by
  dsimp only [t82370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119865_ok,t119866_ok,t119867_ok,t119868_ok]
  decide +kernel
def t82369 : CertTree := (.branch false t119861 [(2,t119862),(6,t119863),(8,t119864)])
theorem t82369_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,8,0,6,4] [] [] t82369 = true := by
  dsimp only [t82369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119861_ok,t119862_ok,t119863_ok,t119864_ok]
  decide +kernel
def t82368 : CertTree := (.branch false t119857 [(2,t119858),(3,t119859),(7,t119860)])
theorem t82368_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,8,0,9,6,4] [] [] t82368 = true := by
  dsimp only [t82368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119857_ok,t119858_ok,t119859_ok,t119860_ok]
  decide +kernel
def t82367 : CertTree := (.branch false t119853 [(2,t119854),(3,t119855),(8,t119856)])
theorem t82367_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,8,9,0,6,4] [] [] t82367 = true := by
  dsimp only [t82367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119853_ok,t119854_ok,t119855_ok,t119856_ok]
  decide +kernel
def t82366 : CertTree := (.branch false t119849 [(2,t119850),(7,t119851),(8,t119852)])
theorem t82366_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,8,0,0,6,4] [] [] t82366 = true := by
  dsimp only [t82366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119849_ok,t119850_ok,t119851_ok,t119852_ok]
  decide +kernel
def t82365 : CertTree := (.branch false t119845 [(2,t119846),(6,t119847),(8,t119848)])
theorem t82365_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,0,9,0,6,4] [] [] t82365 = true := by
  dsimp only [t82365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119845_ok,t119846_ok,t119847_ok,t119848_ok]
  decide +kernel
def t82364 : CertTree := (.branch false t119841 [(2,t119842),(7,t119843),(8,t119844)])
theorem t82364_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,9,0,0,6,4] [] [] t82364 = true := by
  dsimp only [t82364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119841_ok,t119842_ok,t119843_ok,t119844_ok]
  decide +kernel
def t46645 : CertTree := (.conflictDup 6 8 8 11)
theorem t46645_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,8,7,6,4] [] [] t46645 = true := by
  decide +kernel
def t46644 : CertTree := (.advance 9 11 t82395)
theorem t46644_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,8,7,6,4] [] [] t46644 = true := by
  dsimp only [t46644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82395_ok]
  decide +kernel
def t46643 : CertTree := (.advance 9 11 t82394)
theorem t46643_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,8,7,6,4] [] [] t46643 = true := by
  dsimp only [t46643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82394_ok]
  decide +kernel
def t46642 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t46642_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,8,7,6,4] [] [] t46642 = true := by
  decide +kernel
def t46641 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46641_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,8,7,6,4] [9] [] t46641 = true := by
  decide +kernel
def t46640 : CertTree := (.advance 9 11 t82393)
theorem t46640_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,7,6,4] [] [] t46640 = true := by
  dsimp only [t46640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82393_ok]
  decide +kernel
def t46639 : CertTree := (.advance 9 11 t82392)
theorem t46639_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,7,6,4] [] [] t46639 = true := by
  dsimp only [t46639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82392_ok]
  decide +kernel
def t46638 : CertTree := (.conflictDup 3 5 8 11)
theorem t46638_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,7,6,4] [] [] t46638 = true := by
  decide +kernel
def t46637 : CertTree := (.conflictDup 2 4 8 11)
theorem t46637_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,7,6,4] [] [] t46637 = true := by
  decide +kernel
def t46636 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46636_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,7,6,4] [9] [] t46636 = true := by
  decide +kernel
def t46635 : CertTree := (.conflictDup 5 7 8 10)
theorem t46635_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,7,8,6,4] [] [] t46635 = true := by
  decide +kernel
def t46634 : CertTree := (.conflictDup 4 6 8 10)
theorem t46634_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,7,8,6,4] [] [] t46634 = true := by
  decide +kernel
def t46633 : CertTree := (.advance 9 11 t82391)
theorem t46633_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,7,8,6,4] [] [] t46633 = true := by
  dsimp only [t46633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82391_ok]
  decide +kernel
def t46632 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t46632_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,7,8,6,4] [] [] t46632 = true := by
  decide +kernel
def t46631 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46631_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,7,8,6,4] [9] [] t46631 = true := by
  decide +kernel
def t46630 : CertTree := (.conflictDup 6 8 8 10)
theorem t46630_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,7,9,6,4] [] [] t46630 = true := by
  decide +kernel
def t46629 : CertTree := (.advance 9 11 t82390)
theorem t46629_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,7,0,6,4] [] [] t46629 = true := by
  dsimp only [t46629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82390_ok]
  decide +kernel
def t46628 : CertTree := (.advance 9 11 t82389)
theorem t46628_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,7,0,6,4] [] [] t46628 = true := by
  dsimp only [t46628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82389_ok]
  decide +kernel
def t46627 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t46627_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,7,0,6,4] [] [] t46627 = true := by
  decide +kernel
def t46626 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46626_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,7,0,6,4] [9] [] t46626 = true := by
  decide +kernel
def t46625 : CertTree := (.advance 9 11 t82388)
theorem t46625_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,7,9,6,4] [] [] t46625 = true := by
  dsimp only [t46625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82388_ok]
  decide +kernel
def t46624 : CertTree := (.advance 9 11 t82387)
theorem t46624_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,9,7,0,6,4] [] [] t46624 = true := by
  dsimp only [t46624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82387_ok]
  decide +kernel
def t46623 : CertTree := (.advance 9 11 t82386)
theorem t46623_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,0,7,0,6,4] [] [] t46623 = true := by
  dsimp only [t46623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82386_ok]
  decide +kernel
def t46622 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t46622_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,0,7,0,6,4] [] [] t46622 = true := by
  decide +kernel
def t46621 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46621_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,7,0,6,4] [9] [] t46621 = true := by
  decide +kernel
def t46620 : CertTree := (.advance 9 11 t82385)
theorem t46620_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,9,6,4] [] [] t46620 = true := by
  dsimp only [t46620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82385_ok]
  decide +kernel
def t46619 : CertTree := (.advance 9 11 t82384)
theorem t46619_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,7,0,6,4] [] [] t46619 = true := by
  dsimp only [t46619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82384_ok]
  decide +kernel
def t46618 : CertTree := (.advance 9 11 t82383)
theorem t46618_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,7,0,6,4] [] [] t46618 = true := by
  dsimp only [t46618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82383_ok]
  decide +kernel
def t46617 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t46617_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,7,0,6,4] [] [] t46617 = true := by
  decide +kernel
def t46616 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46616_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,0,6,4] [9] [] t46616 = true := by
  decide +kernel
def t46615 : CertTree := (.dual 9 [(1,p 0x44f24418820c2),(1,p 0x3491c318818c2)] [])
theorem t46615_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,9,8,6,4] [] [] t46615 = true := by
  decide +kernel
def t46614 : CertTree := (.conflictDup 4 6 8 10)
theorem t46614_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,7,0,8,6,4] [] [] t46614 = true := by
  decide +kernel
def t46613 : CertTree := (.advance 9 11 t82382)
theorem t46613_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,7,0,8,6,4] [] [] t46613 = true := by
  dsimp only [t46613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82382_ok]
  decide +kernel
def t46612 : CertTree := (.conflictDup 0 3 5 7)
theorem t46612_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,7,0,8,6,4] [] [] t46612 = true := by
  decide +kernel
def t46611 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t46611_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,0,8,6,4] [9] [] t46611 = true := by
  decide +kernel
def t46610 : CertTree := (.conflictDup 6 8 8 10)
theorem t46610_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,8,9,6,4] [] [] t46610 = true := by
  decide +kernel
def t46609 : CertTree := (.advance 9 11 t82381)
theorem t46609_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,7,8,0,6,4] [] [] t46609 = true := by
  dsimp only [t46609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82381_ok]
  decide +kernel
def t46608 : CertTree := (.advance 9 11 t82380)
theorem t46608_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,7,8,0,6,4] [] [] t46608 = true := by
  dsimp only [t46608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82380_ok]
  decide +kernel
def t46607 : CertTree := (.conflictDup 0 3 5 7)
theorem t46607_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,7,8,0,6,4] [] [] t46607 = true := by
  decide +kernel
def t46606 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46606_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,8,0,6,4] [9] [] t46606 = true := by
  decide +kernel
def t46605 : CertTree := (.advance 9 11 t82379)
theorem t46605_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,9,6,4] [] [] t46605 = true := by
  dsimp only [t46605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82379_ok]
  decide +kernel
def t46604 : CertTree := (.advance 9 11 t82378)
theorem t46604_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,9,0,6,4] [] [] t46604 = true := by
  dsimp only [t46604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82378_ok]
  decide +kernel
def t46603 : CertTree := (.advance 9 11 t82377)
theorem t46603_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,7,0,0,6,4] [] [] t46603 = true := by
  dsimp only [t46603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82377_ok]
  decide +kernel
def t46602 : CertTree := (.conflictDup 0 3 5 7)
theorem t46602_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,7,0,0,6,4] [] [] t46602 = true := by
  decide +kernel
def t46601 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46601_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,0,6,4] [9] [] t46601 = true := by
  decide +kernel
def t46600 : CertTree := (.advance 9 11 t82376)
theorem t46600_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,9,6,4] [] [] t46600 = true := by
  dsimp only [t46600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82376_ok]
  decide +kernel
def t46599 : CertTree := (.advance 9 11 t82375)
theorem t46599_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,9,0,6,4] [] [] t46599 = true := by
  dsimp only [t46599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82375_ok]
  decide +kernel
def t46598 : CertTree := (.advance 9 11 t82374)
theorem t46598_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,7,0,0,6,4] [] [] t46598 = true := by
  dsimp only [t46598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82374_ok]
  decide +kernel
def t46597 : CertTree := (.conflictDup 0 3 5 7)
theorem t46597_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,7,0,0,6,4] [] [] t46597 = true := by
  decide +kernel
def t46596 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46596_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,0,6,4] [9] [] t46596 = true := by
  decide +kernel
def t46595 : CertTree := (.advance 9 11 t82373)
theorem t46595_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,9,8,6,4] [] [] t46595 = true := by
  dsimp only [t46595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82373_ok]
  decide +kernel
def t46594 : CertTree := (.conflictDup 5 7 8 10)
theorem t46594_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,0,8,6,4] [] [] t46594 = true := by
  decide +kernel
def t46593 : CertTree := (.advance 9 11 t82372)
theorem t46593_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,0,8,6,4] [] [] t46593 = true := by
  dsimp only [t46593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82372_ok]
  decide +kernel
def t46592 : CertTree := (.conflictDup 0 3 4 6)
theorem t46592_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,0,8,6,4] [] [] t46592 = true := by
  decide +kernel
def t46591 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t46591_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,0,8,6,4] [9] [] t46591 = true := by
  decide +kernel
def t46590 : CertTree := (.advance 9 11 t82371)
theorem t46590_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,9,6,4] [] [] t46590 = true := by
  dsimp only [t46590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82371_ok]
  decide +kernel
def t46589 : CertTree := (.advance 9 11 t82370)
theorem t46589_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,8,0,6,4] [] [] t46589 = true := by
  dsimp only [t46589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82370_ok]
  decide +kernel
def t46588 : CertTree := (.advance 9 11 t82369)
theorem t46588_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,8,0,6,4] [] [] t46588 = true := by
  dsimp only [t46588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82369_ok]
  decide +kernel
def t46587 : CertTree := (.conflictDup 0 3 4 6)
theorem t46587_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,8,0,6,4] [] [] t46587 = true := by
  decide +kernel
def t46586 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46586_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,0,6,4] [9] [] t46586 = true := by
  decide +kernel
def t46585 : CertTree := (.advance 9 11 t82368)
theorem t46585_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,9,6,4] [] [] t46585 = true := by
  dsimp only [t46585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82368_ok]
  decide +kernel
def t46584 : CertTree := (.advance 9 11 t82367)
theorem t46584_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,9,0,6,4] [] [] t46584 = true := by
  dsimp only [t46584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82367_ok]
  decide +kernel
def t46583 : CertTree := (.advance 9 11 t82366)
theorem t46583_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,8,0,0,6,4] [] [] t46583 = true := by
  dsimp only [t46583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82366_ok]
  decide +kernel
def t46582 : CertTree := (.conflictDup 0 3 4 6)
theorem t46582_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,8,0,0,6,4] [] [] t46582 = true := by
  decide +kernel
def t46581 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46581_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,0,6,4] [9] [] t46581 = true := by
  decide +kernel
def t46580 : CertTree := (.conflictDup 3 5 8 10)
theorem t46580_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,9,6,4] [] [] t46580 = true := by
  decide +kernel
def t46579 : CertTree := (.advance 9 11 t82365)
theorem t46579_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,9,0,6,4] [] [] t46579 = true := by
  dsimp only [t46579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82365_ok]
  decide +kernel
def t46578 : CertTree := (.advance 9 11 t82364)
theorem t46578_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,9,0,0,6,4] [] [] t46578 = true := by
  dsimp only [t46578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82364_ok]
  decide +kernel
def t46577 : CertTree := (.conflictDup 0 3 4 6)
theorem t46577_ok : checkTreeNode 12 85 10 [1,2,9,8,7,5,0,0,0,6,4] [] [] t46577 = true := by
  decide +kernel
def t46576 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46576_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,0,6,4] [9] [] t46576 = true := by
  decide +kernel
def t23690 : CertTree := (.branch false t46641 [(2,t46642),(3,t46643),(4,t46644),(6,t46645)])
theorem t23690_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,7,6,4] [] [] t23690 = true := by
  dsimp only [t23690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46641_ok,t46642_ok,t46643_ok,t46644_ok,t46645_ok]
  decide +kernel
def t23689 : CertTree := (.conflictDup 5 7 8 10)
theorem t23689_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,7,6,4] [] [] t23689 = true := by
  decide +kernel
def t23688 : CertTree := (.conflictDup 4 6 8 10)
theorem t23688_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,7,6,4] [] [] t23688 = true := by
  decide +kernel
def t23687 : CertTree := (.branch false t46636 [(2,t46637),(4,t46638),(6,t46639),(7,t46640)])
theorem t23687_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,7,6,4] [] [] t23687 = true := by
  dsimp only [t23687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46636_ok,t46637_ok,t46638_ok,t46639_ok,t46640_ok]
  decide +kernel
def t23686 : CertTree := (.conflictDup 1 3 9 11)
theorem t23686_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,7,6,4] [] [] t23686 = true := by
  decide +kernel
def t23685 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t23685_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,7,6,4] [8] [] t23685 = true := by
  decide +kernel
def t23684 : CertTree := (.branch false t46631 [(2,t46632),(3,t46633),(4,t46634),(6,t46635)])
theorem t23684_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,8,6,4] [] [] t23684 = true := by
  dsimp only [t23684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46631_ok,t46632_ok,t46633_ok,t46634_ok,t46635_ok]
  decide +kernel
def t23683 : CertTree := (.branch false t46626 [(2,t46627),(3,t46628),(4,t46629),(8,t46630)])
theorem t23683_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,7,0,6,4] [] [] t23683 = true := by
  dsimp only [t23683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46626_ok,t46627_ok,t46628_ok,t46629_ok,t46630_ok]
  decide +kernel
def t23682 : CertTree := (.branch false t46621 [(2,t46622),(3,t46623),(6,t46624),(8,t46625)])
theorem t23682_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,7,0,6,4] [] [] t23682 = true := by
  dsimp only [t23682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46621_ok,t46622_ok,t46623_ok,t46624_ok,t46625_ok]
  decide +kernel
def t23681 : CertTree := (.branch false t46616 [(2,t46617),(4,t46618),(6,t46619),(8,t46620)])
theorem t23681_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,7,0,6,4] [] [] t23681 = true := by
  dsimp only [t23681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46616_ok,t46617_ok,t46618_ok,t46619_ok,t46620_ok]
  decide +kernel
def t23680 : CertTree := (.conflictDup 1 3 9 11)
theorem t23680_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,7,0,6,4] [] [] t23680 = true := by
  decide +kernel
def t23679 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23679_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,0,6,4] [8] [] t23679 = true := by
  decide +kernel
def t23678 : CertTree := (.branch false t46611 [(2,t46612),(3,t46613),(4,t46614),(7,t46615)])
theorem t23678_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,8,6,4] [] [] t23678 = true := by
  dsimp only [t23678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46611_ok,t46612_ok,t46613_ok,t46614_ok,t46615_ok]
  decide +kernel
def t23677 : CertTree := (.branch false t46606 [(2,t46607),(3,t46608),(4,t46609),(8,t46610)])
theorem t23677_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,8,0,6,4] [] [] t23677 = true := by
  dsimp only [t23677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46606_ok,t46607_ok,t46608_ok,t46609_ok,t46610_ok]
  decide +kernel
def t23676 : CertTree := (.branch false t46601 [(2,t46602),(3,t46603),(7,t46604),(8,t46605)])
theorem t23676_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,7,0,0,6,4] [] [] t23676 = true := by
  dsimp only [t23676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46601_ok,t46602_ok,t46603_ok,t46604_ok,t46605_ok]
  decide +kernel
def t23675 : CertTree := (.branch false t46596 [(2,t46597),(4,t46598),(7,t46599),(8,t46600)])
theorem t23675_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,7,0,0,6,4] [] [] t23675 = true := by
  dsimp only [t23675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46596_ok,t46597_ok,t46598_ok,t46599_ok,t46600_ok]
  decide +kernel
def t23674 : CertTree := (.conflictDup 1 3 9 11)
theorem t23674_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,7,0,0,6,4] [] [] t23674 = true := by
  decide +kernel
def t23673 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t23673_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,0,6,4] [8] [] t23673 = true := by
  decide +kernel
def t23672 : CertTree := (.branch false t46591 [(2,t46592),(3,t46593),(6,t46594),(7,t46595)])
theorem t23672_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,8,6,4] [] [] t23672 = true := by
  dsimp only [t23672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46591_ok,t46592_ok,t46593_ok,t46594_ok,t46595_ok]
  decide +kernel
def t23671 : CertTree := (.branch false t46586 [(2,t46587),(3,t46588),(6,t46589),(8,t46590)])
theorem t23671_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,8,0,6,4] [] [] t23671 = true := by
  dsimp only [t23671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46586_ok,t46587_ok,t46588_ok,t46589_ok,t46590_ok]
  decide +kernel
def t23670 : CertTree := (.branch false t46581 [(2,t46582),(3,t46583),(7,t46584),(8,t46585)])
theorem t23670_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,0,0,6,4] [] [] t23670 = true := by
  dsimp only [t23670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46581_ok,t46582_ok,t46583_ok,t46584_ok,t46585_ok]
  decide +kernel
def t23669 : CertTree := (.branch false t46576 [(2,t46577),(6,t46578),(7,t46579),(8,t46580)])
theorem t23669_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,0,0,6,4] [] [] t23669 = true := by
  dsimp only [t23669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46576_ok,t46577_ok,t46578_ok,t46579_ok,t46580_ok]
  decide +kernel
def t23668 : CertTree := (.conflictDup 1 3 9 11)
theorem t23668_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,0,0,6,4] [] [] t23668 = true := by
  decide +kernel
def t23667 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t23667_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,0,6,4] [8] [] t23667 = true := by
  decide +kernel
def t11373 : CertTree := (.conflictDup 0 3 9 11)
theorem t11373_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,0,6,4] [] [] t11373 = true := by
  decide +kernel
def t11372 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t11372_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,0,6,4] [7] [] t11372 = true := by
  decide +kernel
def t11336 : CertTree := (.branch false t23685 [(2,t23686),(3,t23687),(4,t23688),(6,t23689),(7,t23690)])
theorem t11336_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,7,6,4] [] [] t11336 = true := by
  dsimp only [t11336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23685_ok,t23686_ok,t23687_ok,t23688_ok,t23689_ok,t23690_ok]
  decide +kernel
def t11335 : CertTree := (.branch false t23679 [(2,t23680),(3,t23681),(4,t23682),(6,t23683),(8,t23684)])
theorem t11335_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,0,6,4] [] [] t11335 = true := by
  dsimp only [t11335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23679_ok,t23680_ok,t23681_ok,t23682_ok,t23683_ok,t23684_ok]
  decide +kernel
def t11334 : CertTree := (.branch false t23673 [(2,t23674),(3,t23675),(4,t23676),(7,t23677),(8,t23678)])
theorem t11334_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,0,6,4] [] [] t11334 = true := by
  dsimp only [t11334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23673_ok,t23674_ok,t23675_ok,t23676_ok,t23677_ok,t23678_ok]
  decide +kernel
def t11333 : CertTree := (.branch false t23667 [(2,t23668),(3,t23669),(6,t23670),(7,t23671),(8,t23672)])
theorem t11333_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,0,6,4] [] [] t11333 = true := by
  dsimp only [t11333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23667_ok,t23668_ok,t23669_ok,t23670_ok,t23671_ok,t23672_ok]
  decide +kernel
end Pure12L85
