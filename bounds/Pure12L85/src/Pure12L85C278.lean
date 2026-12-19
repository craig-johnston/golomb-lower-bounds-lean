import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211016 : CertTree := (.conflictDup 2 5 6 9)
theorem t211016_ok : checkTreeNode 12 85 18 [1,8,12,3,17,4,10,16,6,5,2] [] [] t211016 = true := by
  decide +kernel
def t211015 : CertTree := (.dual 48 [(2,p 0x111ca40c51852882942),(1,p 0x3c62902946),(2,p 0x1e3148),(3,p 0x1a2948),(1,p 0x294a)] [])
theorem t211015_ok : checkTreeNode 12 85 18 [1,8,12,3,0,4,10,16,6,5,2] [17] [] t211015 = true := by
  decide +kernel
def t210558 : CertTree := (.branch false t211015 [(4,t211016)])
theorem t210558_ok : checkTreeNode 12 85 17 [1,8,12,3,0,4,10,16,6,5,2] [] [] t210558 = true := by
  dsimp only [t210558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211015_ok,t211016_ok]
  decide +kernel
def t210557 : CertTree := (.conflictDup 1 3 4 6)
theorem t210557_ok : checkTreeNode 12 85 17 [1,8,12,3,16,4,10,0,6,5,2] [] [] t210557 = true := by
  decide +kernel
def t210556 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210556_ok : checkTreeNode 12 85 17 [1,8,12,3,0,4,10,0,6,5,2] [16] [] t210556 = true := by
  decide +kernel
def t209214 : CertTree := (.conflictDup 4 7 7 11)
theorem t209214_ok : checkTreeNode 12 85 16 [1,9,0,3,15,4,8,14,6,5,2] [] [] t209214 = true := by
  decide +kernel
def t209213 : CertTree := (.conflictDup 1 4 7 11)
theorem t209213_ok : checkTreeNode 12 85 16 [1,9,15,3,0,4,8,14,6,5,2] [] [] t209213 = true := by
  decide +kernel
def t209212 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209212_ok : checkTreeNode 12 85 16 [1,9,0,3,0,4,8,14,6,5,2] [15] [] t209212 = true := by
  decide +kernel
def t209211 : CertTree := (.conflictDup 4 7 7 10)
theorem t209211_ok : checkTreeNode 12 85 16 [1,9,0,3,14,4,8,15,6,5,2] [] [] t209211 = true := by
  decide +kernel
def t209210 : CertTree := (.conflictDup 2 4 4 6)
theorem t209210_ok : checkTreeNode 12 85 16 [1,9,15,3,14,4,8,0,6,5,2] [] [] t209210 = true := by
  decide +kernel
def t209209 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209209_ok : checkTreeNode 12 85 16 [1,9,0,3,14,4,8,0,6,5,2] [15] [] t209209 = true := by
  decide +kernel
def t209208 : CertTree := (.conflictDup 1 4 7 10)
theorem t209208_ok : checkTreeNode 12 85 16 [1,9,14,3,0,4,8,15,6,5,2] [] [] t209208 = true := by
  decide +kernel
def t209207 : CertTree := (.conflictDup 0 4 4 7)
theorem t209207_ok : checkTreeNode 12 85 16 [1,9,14,3,15,4,8,0,6,5,2] [] [] t209207 = true := by
  decide +kernel
def t209206 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209206_ok : checkTreeNode 12 85 16 [1,9,14,3,0,4,8,0,6,5,2] [15] [] t209206 = true := by
  decide +kernel
def t209205 : CertTree := (.conflictDup 3 5 7 9)
theorem t209205_ok : checkTreeNode 12 85 16 [1,8,0,3,15,4,10,12,6,5,2] [] [] t209205 = true := by
  decide +kernel
def t209204 : CertTree := (.conflictDup 1 3 7 10)
theorem t209204_ok : checkTreeNode 12 85 16 [1,8,15,3,0,4,10,12,6,5,2] [] [] t209204 = true := by
  decide +kernel
def t209203 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209203_ok : checkTreeNode 12 85 16 [1,8,0,3,0,4,10,12,6,5,2] [15] [] t209203 = true := by
  decide +kernel
def t209202 : CertTree := (.branch false t210556 [(4,t210557),(7,t210558)])
theorem t209202_ok : checkTreeNode 12 85 16 [1,8,12,3,0,4,10,0,6,5,2] [] [] t209202 = true := by
  dsimp only [t209202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210556_ok,t210557_ok,t210558_ok]
  decide +kernel
def t209201 : CertTree := (.conflictDup 0 4 7 9)
theorem t209201_ok : checkTreeNode 12 85 16 [1,12,8,3,0,4,6,15,9,5,2] [] [] t209201 = true := by
  decide +kernel
def t209200 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t209200_ok : checkTreeNode 12 85 16 [1,12,8,3,15,4,6,0,9,5,2] [] [] t209200 = true := by
  decide +kernel
def t209199 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209199_ok : checkTreeNode 12 85 16 [1,12,8,3,0,4,6,0,9,5,2] [15] [] t209199 = true := by
  decide +kernel
def t204985 : CertTree := (.branch false t209212 [(2,t209213),(4,t209214)])
theorem t204985_ok : checkTreeNode 12 85 15 [1,9,0,3,0,4,8,14,6,5,2] [] [] t204985 = true := by
  dsimp only [t204985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209212_ok,t209213_ok,t209214_ok]
  decide +kernel
def t204984 : CertTree := (.branch false t209209 [(2,t209210),(7,t209211)])
theorem t204984_ok : checkTreeNode 12 85 15 [1,9,0,3,14,4,8,0,6,5,2] [] [] t204984 = true := by
  dsimp only [t204984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209209_ok,t209210_ok,t209211_ok]
  decide +kernel
def t204983 : CertTree := (.branch false t209206 [(4,t209207),(7,t209208)])
theorem t204983_ok : checkTreeNode 12 85 15 [1,9,14,3,0,4,8,0,6,5,2] [] [] t204983 = true := by
  dsimp only [t204983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209206_ok,t209207_ok,t209208_ok]
  decide +kernel
def t204982 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t204982_ok : checkTreeNode 12 85 15 [1,9,0,3,0,4,8,0,6,5,2] [14] [] t204982 = true := by
  decide +kernel
def t204981 : CertTree := (.branch false t209203 [(2,t209204),(4,t209205)])
theorem t204981_ok : checkTreeNode 12 85 15 [1,8,0,3,0,4,10,12,6,5,2] [] [] t204981 = true := by
  dsimp only [t204981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209203_ok,t209204_ok,t209205_ok]
  decide +kernel
def t204980 : CertTree := (.advance 2 4 t209202)
theorem t204980_ok : checkTreeNode 12 85 15 [1,8,12,3,0,4,10,0,6,5,2] [] [] t204980 = true := by
  dsimp only [t204980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209202_ok]
  decide +kernel
def t204979 : CertTree := (.conflictDup 6 8 8 11)
theorem t204979_ok : checkTreeNode 12 85 15 [1,9,0,3,8,4,14,6,13,5,2] [] [] t204979 = true := by
  decide +kernel
def t204978 : CertTree := (.conflictDup 1 4 7 11)
theorem t204978_ok : checkTreeNode 12 85 15 [1,9,14,3,8,4,0,6,13,5,2] [] [] t204978 = true := by
  decide +kernel
def t204977 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204977_ok : checkTreeNode 12 85 15 [1,9,0,3,8,4,0,6,13,5,2] [14] [] t204977 = true := by
  decide +kernel
def t204976 : CertTree := (.branch false t209199 [(4,t209200),(7,t209201)])
theorem t204976_ok : checkTreeNode 12 85 15 [1,12,8,3,0,4,6,0,9,5,2] [] [] t204976 = true := by
  dsimp only [t204976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209199_ok,t209200_ok,t209201_ok]
  decide +kernel
def t204975 : CertTree := (.conflictDup 0 3 8 11)
theorem t204975_ok : checkTreeNode 12 85 15 [1,12,8,3,0,4,6,9,14,5,2] [] [] t204975 = true := by
  decide +kernel
def t204974 : CertTree := (.conflictDup 0 4 4 7)
theorem t204974_ok : checkTreeNode 12 85 15 [1,12,8,3,14,4,6,9,0,5,2] [] [] t204974 = true := by
  decide +kernel
def t204973 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204973_ok : checkTreeNode 12 85 15 [1,12,8,3,0,4,6,9,0,5,2] [14] [] t204973 = true := by
  decide +kernel
def t204972 : CertTree := (.conflictDup 2 5 7 10)
theorem t204972_ok : checkTreeNode 12 85 15 [1,8,14,3,12,4,6,11,13,5,2] [] [] t204972 = true := by
  decide +kernel
def t204971 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204971_ok : checkTreeNode 12 85 15 [1,8,0,3,12,4,6,11,13,5,2] [14] [] t204971 = true := by
  decide +kernel
def t193993 : CertTree := (.branch false t204982 [(2,t204983),(4,t204984),(7,t204985)])
theorem t193993_ok : checkTreeNode 12 85 14 [1,9,0,3,0,4,8,0,6,5,2] [] [] t193993 = true := by
  dsimp only [t193993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204982_ok,t204983_ok,t204984_ok,t204985_ok]
  decide +kernel
def t193992 : CertTree := (.advance 5 7 t204981)
theorem t193992_ok : checkTreeNode 12 85 14 [1,8,0,3,0,4,10,12,6,5,2] [] [] t193992 = true := by
  dsimp only [t193992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204981_ok]
  decide +kernel
def t193991 : CertTree := (.advance 5 7 t204980)
theorem t193991_ok : checkTreeNode 12 85 14 [1,8,12,3,0,4,10,0,6,5,2] [] [] t193991 = true := by
  dsimp only [t193991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204980_ok]
  decide +kernel
def t193990 : CertTree := (.branch false t204977 [(2,t204978),(6,t204979)])
theorem t193990_ok : checkTreeNode 12 85 14 [1,9,0,3,8,4,0,6,13,5,2] [] [] t193990 = true := by
  dsimp only [t193990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204977_ok,t204978_ok,t204979_ok]
  decide +kernel
def t193989 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t193989_ok : checkTreeNode 12 85 14 [1,9,0,3,8,4,13,6,0,5,2] [] [] t193989 = true := by
  decide +kernel
def t193988 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t193988_ok : checkTreeNode 12 85 14 [1,9,13,3,8,4,0,6,0,5,2] [] [] t193988 = true := by
  decide +kernel
def t193987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193987_ok : checkTreeNode 12 85 14 [1,9,0,3,8,4,0,6,0,5,2] [13] [] t193987 = true := by
  decide +kernel
def t193986 : CertTree := (.advance 8 10 t204976)
theorem t193986_ok : checkTreeNode 12 85 14 [1,12,8,3,0,4,6,0,9,5,2] [] [] t193986 = true := by
  dsimp only [t193986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204976_ok]
  decide +kernel
def t193985 : CertTree := (.branch false t204973 [(4,t204974),(8,t204975)])
theorem t193985_ok : checkTreeNode 12 85 14 [1,12,8,3,0,4,6,9,0,5,2] [] [] t193985 = true := by
  dsimp only [t193985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204973_ok,t204974_ok,t204975_ok]
  decide +kernel
def t193984 : CertTree := (.conflictDup 0 4 7 9)
theorem t193984_ok : checkTreeNode 12 85 14 [1,8,12,3,0,4,6,13,11,5,2] [] [] t193984 = true := by
  decide +kernel
def t193983 : CertTree := (.conflictDup 3 5 8 10)
theorem t193983_ok : checkTreeNode 12 85 14 [1,8,12,3,13,4,6,0,11,5,2] [] [] t193983 = true := by
  decide +kernel
def t193982 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t193982_ok : checkTreeNode 12 85 14 [1,8,12,3,0,4,6,0,11,5,2] [13] [] t193982 = true := by
  decide +kernel
def t193981 : CertTree := (.branch false t204971 [(2,t204972)])
theorem t193981_ok : checkTreeNode 12 85 14 [1,8,0,3,12,4,6,11,13,5,2] [] [] t193981 = true := by
  dsimp only [t193981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204971_ok,t204972_ok]
  decide +kernel
def t193980 : CertTree := (.conflictDup 1 3 5 8)
theorem t193980_ok : checkTreeNode 12 85 14 [1,8,13,3,12,4,6,11,0,5,2] [] [] t193980 = true := by
  decide +kernel
def t193979 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193979_ok : checkTreeNode 12 85 14 [1,8,0,3,12,4,6,11,0,5,2] [13] [] t193979 = true := by
  decide +kernel
def t193978 : CertTree := (.conflictDup 6 8 8 11)
theorem t193978_ok : checkTreeNode 12 85 14 [1,8,0,3,11,4,6,13,12,5,2] [] [] t193978 = true := by
  decide +kernel
def t193977 : CertTree := (.conflictDup 1 3 4 7)
theorem t193977_ok : checkTreeNode 12 85 14 [1,8,13,3,11,4,6,0,12,5,2] [] [] t193977 = true := by
  decide +kernel
def t193976 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193976_ok : checkTreeNode 12 85 14 [1,8,0,3,11,4,6,0,12,5,2] [13] [] t193976 = true := by
  decide +kernel
def t172218 : CertTree := (.advance 8 11 t193993)
theorem t172218_ok : checkTreeNode 12 85 13 [1,9,0,3,0,4,8,0,6,5,2] [] [] t172218 = true := by
  dsimp only [t172218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193993_ok]
  decide +kernel
def t172217 : CertTree := (.conflictDup 5 7 7 9)
theorem t172217_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,12,10,6,5,2] [] [] t172217 = true := by
  decide +kernel
def t172216 : CertTree := (.conflictDup 4 6 7 9)
theorem t172216_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,0,10,6,5,2] [] [] t172216 = true := by
  decide +kernel
def t172215 : CertTree := (.conflictDup 1 4 7 11)
theorem t172215_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,0,10,6,5,2] [] [] t172215 = true := by
  decide +kernel
def t172214 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172214_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,0,10,6,5,2] [12] [] t172214 = true := by
  decide +kernel
def t172213 : CertTree := (.advance 8 11 t193992)
theorem t172213_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,10,12,6,5,2] [] [] t172213 = true := by
  dsimp only [t172213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193992_ok]
  decide +kernel
def t172212 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t172212_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,10,0,6,5,2] [] [] t172212 = true := by
  decide +kernel
def t172211 : CertTree := (.advance 8 11 t193991)
theorem t172211_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,10,0,6,5,2] [] [] t172211 = true := by
  dsimp only [t172211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193991_ok]
  decide +kernel
def t172210 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172210_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,10,0,6,5,2] [12] [] t172210 = true := by
  decide +kernel
def t172209 : CertTree := (.branch false t193987 [(2,t193988),(6,t193989),(8,t193990)])
theorem t172209_ok : checkTreeNode 12 85 13 [1,9,0,3,8,4,0,6,0,5,2] [] [] t172209 = true := by
  dsimp only [t172209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193987_ok,t193988_ok,t193989_ok,t193990_ok]
  decide +kernel
def t172208 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t172208_ok : checkTreeNode 12 85 13 [1,0,8,3,0,4,6,12,9,5,2] [] [] t172208 = true := by
  decide +kernel
def t172207 : CertTree := (.conflictDup 4 6 8 11)
theorem t172207_ok : checkTreeNode 12 85 13 [1,0,8,3,12,4,6,0,9,5,2] [] [] t172207 = true := by
  decide +kernel
def t172206 : CertTree := (.advance 0 2 t193986)
theorem t172206_ok : checkTreeNode 12 85 13 [1,12,8,3,0,4,6,0,9,5,2] [] [] t172206 = true := by
  dsimp only [t172206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193986_ok]
  decide +kernel
def t172205 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t172205_ok : checkTreeNode 12 85 13 [1,0,8,3,0,4,6,0,9,5,2] [12] [] t172205 = true := by
  decide +kernel
def t172204 : CertTree := (.conflictDup 5 8 8 11)
theorem t172204_ok : checkTreeNode 12 85 13 [1,0,8,3,0,4,6,9,12,5,2] [] [] t172204 = true := by
  decide +kernel
def t172203 : CertTree := (.conflictDup 3 5 6 8)
theorem t172203_ok : checkTreeNode 12 85 13 [1,0,8,3,12,4,6,9,0,5,2] [] [] t172203 = true := by
  decide +kernel
def t172202 : CertTree := (.advance 0 2 t193985)
theorem t172202_ok : checkTreeNode 12 85 13 [1,12,8,3,0,4,6,9,0,5,2] [] [] t172202 = true := by
  dsimp only [t172202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193985_ok]
  decide +kernel
def t172201 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t172201_ok : checkTreeNode 12 85 13 [1,0,8,3,0,4,6,9,0,5,2] [12] [] t172201 = true := by
  decide +kernel
def t172200 : CertTree := (.conflictDup 6 8 8 11)
theorem t172200_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,12,11,5,2] [] [] t172200 = true := by
  decide +kernel
def t172199 : CertTree := (.conflictDup 4 6 8 10)
theorem t172199_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,6,0,11,5,2] [] [] t172199 = true := by
  decide +kernel
def t172198 : CertTree := (.branch false t193982 [(4,t193983),(7,t193984)])
theorem t172198_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,6,0,11,5,2] [] [] t172198 = true := by
  dsimp only [t172198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193982_ok,t193983_ok,t193984_ok]
  decide +kernel
def t172197 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172197_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,0,11,5,2] [12] [] t172197 = true := by
  decide +kernel
def t172196 : CertTree := (.conflictDup 6 8 8 10)
theorem t172196_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,11,12,5,2] [] [] t172196 = true := by
  decide +kernel
def t172195 : CertTree := (.branch false t193979 [(2,t193980),(8,t193981)])
theorem t172195_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,6,11,0,5,2] [] [] t172195 = true := by
  dsimp only [t172195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193979_ok,t193980_ok,t193981_ok]
  decide +kernel
def t172194 : CertTree := (.conflictDup 0 3 5 8)
theorem t172194_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,6,11,0,5,2] [] [] t172194 = true := by
  decide +kernel
def t172193 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172193_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,11,0,5,2] [12] [] t172193 = true := by
  decide +kernel
def t172192 : CertTree := (.branch false t193976 [(2,t193977),(7,t193978)])
theorem t172192_ok : checkTreeNode 12 85 13 [1,8,0,3,11,4,6,0,12,5,2] [] [] t172192 = true := by
  dsimp only [t172192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193976_ok,t193977_ok,t193978_ok]
  decide +kernel
def t172191 : CertTree := (.conflictDup 3 6 6 8)
theorem t172191_ok : checkTreeNode 12 85 13 [1,8,0,3,11,4,6,12,0,5,2] [] [] t172191 = true := by
  decide +kernel
def t172190 : CertTree := (.conflictDup 0 3 4 7)
theorem t172190_ok : checkTreeNode 12 85 13 [1,8,12,3,11,4,6,0,0,5,2] [] [] t172190 = true := by
  decide +kernel
def t172189 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172189_ok : checkTreeNode 12 85 13 [1,8,0,3,11,4,6,0,0,5,2] [12] [] t172189 = true := by
  decide +kernel
def t172188 : CertTree := (.conflictDup 1 3 8 11)
theorem t172188_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,0,12,5,2] [] [] t172188 = true := by
  decide +kernel
def t172187 : CertTree := (.conflictDup 1 4 5 8)
theorem t172187_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,12,0,5,2] [] [] t172187 = true := by
  decide +kernel
def t172186 : CertTree := (.conflictDup 1 4 4 7)
theorem t172186_ok : checkTreeNode 12 85 13 [1,8,11,3,12,4,6,0,0,5,2] [] [] t172186 = true := by
  decide +kernel
def t172185 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t172185_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,0,0,5,2] [12] [] t172185 = true := by
  decide +kernel
def t137640 : CertTree := (.advance 5 7 t172218)
theorem t137640_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,8,0,6,5,2] [] [] t137640 = true := by
  dsimp only [t137640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172218_ok]
  decide +kernel
def t137639 : CertTree := (.branch false t172214 [(2,t172215),(4,t172216),(6,t172217)])
theorem t137639_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,0,10,6,5,2] [] [] t137639 = true := by
  dsimp only [t137639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172214_ok,t172215_ok,t172216_ok,t172217_ok]
  decide +kernel
def t137638 : CertTree := (.branch false t172210 [(2,t172211),(4,t172212),(7,t172213)])
theorem t137638_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,10,0,6,5,2] [] [] t137638 = true := by
  dsimp only [t137638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172210_ok,t172211_ok,t172212_ok,t172213_ok]
  decide +kernel
def t137637 : CertTree := (.conflictDup 5 8 8 11)
theorem t137637_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,8,6,11,5,2] [] [] t137637 = true := by
  decide +kernel
def t137636 : CertTree := (.conflictDup 3 5 6 8)
theorem t137636_ok : checkTreeNode 12 85 12 [1,9,0,3,11,4,8,6,0,5,2] [] [] t137636 = true := by
  decide +kernel
def t137635 : CertTree := (.conflictDup 2 4 6 8)
theorem t137635_ok : checkTreeNode 12 85 12 [1,9,11,3,0,4,8,6,0,5,2] [] [] t137635 = true := by
  decide +kernel
def t137634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137634_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,8,6,0,5,2] [11] [] t137634 = true := by
  decide +kernel
def t137633 : CertTree := (.advance 4 6 t172209)
theorem t137633_ok : checkTreeNode 12 85 12 [1,9,0,3,8,4,0,6,0,5,2] [] [] t137633 = true := by
  dsimp only [t137633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172209_ok]
  decide +kernel
def t137632 : CertTree := (.conflictDup 6 8 8 11)
theorem t137632_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,11,6,10,5,2] [] [] t137632 = true := by
  decide +kernel
def t137631 : CertTree := (.conflictDup 4 6 8 10)
theorem t137631_ok : checkTreeNode 12 85 12 [1,8,0,3,11,4,0,6,10,5,2] [] [] t137631 = true := by
  decide +kernel
def t137630 : CertTree := (.conflictDup 0 4 7 11)
theorem t137630_ok : checkTreeNode 12 85 12 [1,8,11,3,0,4,0,6,10,5,2] [] [] t137630 = true := by
  decide +kernel
def t137629 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137629_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,0,6,10,5,2] [11] [] t137629 = true := by
  decide +kernel
def t137628 : CertTree := (.conflictDup 6 8 8 10)
theorem t137628_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,10,6,11,5,2] [] [] t137628 = true := by
  decide +kernel
def t137627 : CertTree := (.conflictDup 3 5 5 7)
theorem t137627_ok : checkTreeNode 12 85 12 [1,8,0,3,11,4,10,6,0,5,2] [] [] t137627 = true := by
  decide +kernel
def t137626 : CertTree := (.conflictDup 0 3 5 8)
theorem t137626_ok : checkTreeNode 12 85 12 [1,8,11,3,0,4,10,6,0,5,2] [] [] t137626 = true := by
  decide +kernel
def t137625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137625_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,10,6,0,5,2] [11] [] t137625 = true := by
  decide +kernel
def t137624 : CertTree := (.conflictDup 3 6 7 9)
theorem t137624_ok : checkTreeNode 12 85 12 [1,8,0,3,10,4,0,6,11,5,2] [] [] t137624 = true := by
  decide +kernel
def t137623 : CertTree := (.conflictDup 3 6 6 8)
theorem t137623_ok : checkTreeNode 12 85 12 [1,8,0,3,10,4,11,6,0,5,2] [] [] t137623 = true := by
  decide +kernel
def t137622 : CertTree := (.conflictDup 2 4 4 6)
theorem t137622_ok : checkTreeNode 12 85 12 [1,8,11,3,10,4,0,6,0,5,2] [] [] t137622 = true := by
  decide +kernel
def t137621 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137621_ok : checkTreeNode 12 85 12 [1,8,0,3,10,4,0,6,0,5,2] [11] [] t137621 = true := by
  decide +kernel
def t137620 : CertTree := (.conflictDup 1 3 8 11)
theorem t137620_ok : checkTreeNode 12 85 12 [1,8,10,3,0,4,0,6,11,5,2] [] [] t137620 = true := by
  decide +kernel
def t137619 : CertTree := (.conflictDup 1 4 5 8)
theorem t137619_ok : checkTreeNode 12 85 12 [1,8,10,3,0,4,11,6,0,5,2] [] [] t137619 = true := by
  decide +kernel
def t137618 : CertTree := (.conflictDup 1 3 3 6)
theorem t137618_ok : checkTreeNode 12 85 12 [1,8,10,3,11,4,0,6,0,5,2] [] [] t137618 = true := by
  decide +kernel
def t137617 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t137617_ok : checkTreeNode 12 85 12 [1,8,10,3,0,4,0,6,0,5,2] [11] [] t137617 = true := by
  decide +kernel
def t137616 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137616_ok : checkTreeNode 12 85 12 [1,0,9,3,0,4,6,11,8,5,2] [] [] t137616 = true := by
  decide +kernel
def t137615 : CertTree := (.conflictDup 4 6 8 11)
theorem t137615_ok : checkTreeNode 12 85 12 [1,0,9,3,11,4,6,0,8,5,2] [] [] t137615 = true := by
  decide +kernel
def t137614 : CertTree := (.conflictDup 0 2 2 4)
theorem t137614_ok : checkTreeNode 12 85 12 [1,11,9,3,0,4,6,0,8,5,2] [] [] t137614 = true := by
  decide +kernel
def t137613 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137613_ok : checkTreeNode 12 85 12 [1,0,9,3,0,4,6,0,8,5,2] [11] [] t137613 = true := by
  decide +kernel
def t137612 : CertTree := (.branch false t172205 [(1,t172206),(4,t172207),(7,t172208)])
theorem t137612_ok : checkTreeNode 12 85 12 [1,0,8,3,0,4,6,0,9,5,2] [] [] t137612 = true := by
  dsimp only [t137612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172205_ok,t172206_ok,t172207_ok,t172208_ok]
  decide +kernel
def t137611 : CertTree := (.branch false t172201 [(1,t172202),(4,t172203),(8,t172204)])
theorem t137611_ok : checkTreeNode 12 85 12 [1,0,8,3,0,4,6,9,0,5,2] [] [] t137611 = true := by
  dsimp only [t137611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172201_ok,t172202_ok,t172203_ok,t172204_ok]
  decide +kernel
def t137610 : CertTree := (.branch false t172197 [(2,t172198),(4,t172199),(7,t172200)])
theorem t137610_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,0,11,5,2] [] [] t137610 = true := by
  dsimp only [t137610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172197_ok,t172198_ok,t172199_ok,t172200_ok]
  decide +kernel
def t137609 : CertTree := (.branch false t172193 [(2,t172194),(4,t172195),(8,t172196)])
theorem t137609_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,11,0,5,2] [] [] t137609 = true := by
  dsimp only [t137609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172193_ok,t172194_ok,t172195_ok,t172196_ok]
  decide +kernel
def t137608 : CertTree := (.branch false t172189 [(2,t172190),(7,t172191),(8,t172192)])
theorem t137608_ok : checkTreeNode 12 85 12 [1,8,0,3,11,4,6,0,0,5,2] [] [] t137608 = true := by
  dsimp only [t137608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172189_ok,t172190_ok,t172191_ok,t172192_ok]
  decide +kernel
def t137607 : CertTree := (.branch false t172185 [(4,t172186),(7,t172187),(8,t172188)])
theorem t137607_ok : checkTreeNode 12 85 12 [1,8,11,3,0,4,6,0,0,5,2] [] [] t137607 = true := by
  dsimp only [t137607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172185_ok,t172186_ok,t172187_ok,t172188_ok]
  decide +kernel
def t137606 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137606_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,0,0,5,2] [11] [] t137606 = true := by
  decide +kernel
def t137605 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t137605_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,10,11,8,5,2] [] [] t137605 = true := by
  decide +kernel
def t137604 : CertTree := (.conflictDup 4 6 8 11)
theorem t137604_ok : checkTreeNode 12 85 12 [1,0,6,3,11,4,10,0,8,5,2] [] [] t137604 = true := by
  decide +kernel
def t137603 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t137603_ok : checkTreeNode 12 85 12 [1,11,6,3,0,4,10,0,8,5,2] [] [] t137603 = true := by
  decide +kernel
def t137602 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137602_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,10,0,8,5,2] [11] [] t137602 = true := by
  decide +kernel
def t137601 : CertTree := (.conflictDup 6 8 8 11)
theorem t137601_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,10,8,11,5,2] [] [] t137601 = true := by
  decide +kernel
def t137600 : CertTree := (.conflictDup 3 6 6 8)
theorem t137600_ok : checkTreeNode 12 85 12 [1,0,6,3,11,4,10,8,0,5,2] [] [] t137600 = true := by
  decide +kernel
def t137599 : CertTree := (.conflictDup 0 3 6 8)
theorem t137599_ok : checkTreeNode 12 85 12 [1,11,6,3,0,4,10,8,0,5,2] [] [] t137599 = true := by
  decide +kernel
def t137598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137598_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,10,8,0,5,2] [11] [] t137598 = true := by
  decide +kernel
def t137597 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t137597_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,8,11,10,5,2] [] [] t137597 = true := by
  decide +kernel
def t137596 : CertTree := (.conflictDup 4 6 8 10)
theorem t137596_ok : checkTreeNode 12 85 12 [1,0,6,3,11,4,8,0,10,5,2] [] [] t137596 = true := by
  decide +kernel
def t137595 : CertTree := (.conflictDup 1 3 8 11)
theorem t137595_ok : checkTreeNode 12 85 12 [1,11,6,3,0,4,8,0,10,5,2] [] [] t137595 = true := by
  decide +kernel
def t137594 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137594_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,8,0,10,5,2] [11] [] t137594 = true := by
  decide +kernel
def t137593 : CertTree := (.conflictDup 6 8 8 11)
theorem t137593_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,8,10,11,5,2] [] [] t137593 = true := by
  decide +kernel
def t137592 : CertTree := (.conflictDup 3 6 6 8)
theorem t137592_ok : checkTreeNode 12 85 12 [1,0,6,3,11,4,8,10,0,5,2] [] [] t137592 = true := by
  decide +kernel
def t137591 : CertTree := (.conflictDup 0 3 6 8)
theorem t137591_ok : checkTreeNode 12 85 12 [1,11,6,3,0,4,8,10,0,5,2] [] [] t137591 = true := by
  decide +kernel
def t137590 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137590_ok : checkTreeNode 12 85 12 [1,0,6,3,0,4,8,10,0,5,2] [11] [] t137590 = true := by
  decide +kernel
def t99102 : CertTree := (.advance 8 10 t137640)
theorem t99102_ok : checkTreeNode 12 85 11 [1,9,0,3,0,4,8,0,6,5,2] [] [] t99102 = true := by
  dsimp only [t99102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137640_ok]
  decide +kernel
def t99101 : CertTree := (.advance 8 10 t137639)
theorem t99101_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,10,6,5,2] [] [] t99101 = true := by
  dsimp only [t99101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137639_ok]
  decide +kernel
def t99100 : CertTree := (.advance 8 10 t137638)
theorem t99100_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,10,0,6,5,2] [] [] t99100 = true := by
  dsimp only [t99100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137638_ok]
  decide +kernel
def t99099 : CertTree := (.conflictDup 3 5 8 11)
theorem t99099_ok : checkTreeNode 12 85 11 [1,8,0,3,10,4,0,0,6,5,2] [] [] t99099 = true := by
  decide +kernel
def t99098 : CertTree := (.conflictDup 2 4 8 11)
theorem t99098_ok : checkTreeNode 12 85 11 [1,8,10,3,0,4,0,0,6,5,2] [] [] t99098 = true := by
  decide +kernel
def t99097 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t99097_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,0,6,5,2] [10] [] t99097 = true := by
  decide +kernel
def t99096 : CertTree := (.branch false t137634 [(2,t137635),(4,t137636),(8,t137637)])
theorem t99096_ok : checkTreeNode 12 85 11 [1,9,0,3,0,4,8,6,0,5,2] [] [] t99096 = true := by
  dsimp only [t99096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137634_ok,t137635_ok,t137636_ok,t137637_ok]
  decide +kernel
def t99095 : CertTree := (.advance 3 5 t137633)
theorem t99095_ok : checkTreeNode 12 85 11 [1,9,0,3,8,4,0,6,0,5,2] [] [] t99095 = true := by
  dsimp only [t99095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137633_ok]
  decide +kernel
def t99094 : CertTree := (.conflictDup 6 8 8 10)
theorem t99094_ok : checkTreeNode 12 85 11 [1,0,8,3,0,4,9,6,10,5,2] [] [] t99094 = true := by
  decide +kernel
def t99093 : CertTree := (.conflictDup 3 5 5 7)
theorem t99093_ok : checkTreeNode 12 85 11 [1,0,8,3,10,4,9,6,0,5,2] [] [] t99093 = true := by
  decide +kernel
def t99092 : CertTree := (.conflictDup 0 3 5 8)
theorem t99092_ok : checkTreeNode 12 85 11 [1,10,8,3,0,4,9,6,0,5,2] [] [] t99092 = true := by
  decide +kernel
def t99091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99091_ok : checkTreeNode 12 85 11 [1,0,8,3,0,4,9,6,0,5,2] [10] [] t99091 = true := by
  decide +kernel
def t99090 : CertTree := (.branch false t137629 [(2,t137630),(4,t137631),(6,t137632)])
theorem t99090_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,6,10,5,2] [] [] t99090 = true := by
  dsimp only [t99090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137629_ok,t137630_ok,t137631_ok,t137632_ok]
  decide +kernel
def t99089 : CertTree := (.branch false t137625 [(2,t137626),(4,t137627),(8,t137628)])
theorem t99089_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,10,6,0,5,2] [] [] t99089 = true := by
  dsimp only [t99089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137625_ok,t137626_ok,t137627_ok,t137628_ok]
  decide +kernel
def t99088 : CertTree := (.branch false t137621 [(2,t137622),(6,t137623),(8,t137624)])
theorem t99088_ok : checkTreeNode 12 85 11 [1,8,0,3,10,4,0,6,0,5,2] [] [] t99088 = true := by
  dsimp only [t99088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137621_ok,t137622_ok,t137623_ok,t137624_ok]
  decide +kernel
def t99087 : CertTree := (.branch false t137617 [(4,t137618),(6,t137619),(8,t137620)])
theorem t99087_ok : checkTreeNode 12 85 11 [1,8,10,3,0,4,0,6,0,5,2] [] [] t99087 = true := by
  dsimp only [t99087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137617_ok,t137618_ok,t137619_ok,t137620_ok]
  decide +kernel
def t99086 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99086_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,6,0,5,2] [10] [] t99086 = true := by
  decide +kernel
def t99085 : CertTree := (.branch false t137613 [(1,t137614),(4,t137615),(7,t137616)])
theorem t99085_ok : checkTreeNode 12 85 11 [1,0,9,3,0,4,6,0,8,5,2] [] [] t99085 = true := by
  dsimp only [t99085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137613_ok,t137614_ok,t137615_ok,t137616_ok]
  decide +kernel
def t99084 : CertTree := (.advance 2 4 t137612)
theorem t99084_ok : checkTreeNode 12 85 11 [1,0,8,3,0,4,6,0,9,5,2] [] [] t99084 = true := by
  dsimp only [t99084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137612_ok]
  decide +kernel
def t99083 : CertTree := (.advance 2 4 t137611)
theorem t99083_ok : checkTreeNode 12 85 11 [1,0,8,3,0,4,6,9,0,5,2] [] [] t99083 = true := by
  dsimp only [t99083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137611_ok]
  decide +kernel
def t99082 : CertTree := (.branch false t137606 [(2,t137607),(4,t137608),(7,t137609),(8,t137610)])
theorem t99082_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,6,0,0,5,2] [] [] t99082 = true := by
  dsimp only [t99082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137606_ok,t137607_ok,t137608_ok,t137609_ok,t137610_ok]
  decide +kernel
def t99081 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t99081_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,0,10,8,5,2] [] [] t99081 = true := by
  decide +kernel
def t99080 : CertTree := (.branch false t137602 [(1,t137603),(4,t137604),(7,t137605)])
theorem t99080_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,10,0,8,5,2] [] [] t99080 = true := by
  dsimp only [t99080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137602_ok,t137603_ok,t137604_ok,t137605_ok]
  decide +kernel
def t99079 : CertTree := (.conflictDup 3 5 8 10)
theorem t99079_ok : checkTreeNode 12 85 11 [1,0,6,3,10,4,0,0,8,5,2] [] [] t99079 = true := by
  decide +kernel
def t99078 : CertTree := (.dual 3 [(1,p 0x4d11ce61a2948)] [])
theorem t99078_ok : checkTreeNode 12 85 11 [1,10,6,3,0,4,0,0,8,5,2] [] [] t99078 = true := by
  decide +kernel
def t99077 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t99077_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,0,0,8,5,2] [10] [] t99077 = true := by
  decide +kernel
def t99076 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t99076_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,0,8,10,5,2] [] [] t99076 = true := by
  decide +kernel
def t99075 : CertTree := (.branch false t137598 [(1,t137599),(4,t137600),(8,t137601)])
theorem t99075_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,10,8,0,5,2] [] [] t99075 = true := by
  dsimp only [t99075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137598_ok,t137599_ok,t137600_ok,t137601_ok]
  decide +kernel
def t99074 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t99074_ok : checkTreeNode 12 85 11 [1,0,6,3,10,4,0,8,0,5,2] [] [] t99074 = true := by
  decide +kernel
def t99073 : CertTree := (.dual 16 [(1,p 0x172d282241cc3462903146),(1,p 0x172d282241cc3462902946),(1,p 0x1725282241cc3462902946),(4,p 0x39ce)] [])
theorem t99073_ok : checkTreeNode 12 85 11 [1,10,6,3,0,4,0,8,0,5,2] [] [] t99073 = true := by
  decide +kernel
def t99072 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t99072_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,0,8,0,5,2] [10] [] t99072 = true := by
  decide +kernel
def t99071 : CertTree := (.branch false t137594 [(1,t137595),(4,t137596),(7,t137597)])
theorem t99071_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,8,0,10,5,2] [] [] t99071 = true := by
  dsimp only [t99071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137594_ok,t137595_ok,t137596_ok,t137597_ok]
  decide +kernel
def t99070 : CertTree := (.branch false t137590 [(1,t137591),(4,t137592),(8,t137593)])
theorem t99070_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,8,10,0,5,2] [] [] t99070 = true := by
  dsimp only [t99070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137590_ok,t137591_ok,t137592_ok,t137593_ok]
  decide +kernel
def t99069 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t99069_ok : checkTreeNode 12 85 11 [1,0,6,3,10,4,8,0,0,5,2] [] [] t99069 = true := by
  decide +kernel
def t99068 : CertTree := (.dual 5 [(1,p 0x1744841c420c3462902946),(2,p 0x264210)] [])
theorem t99068_ok : checkTreeNode 12 85 11 [1,10,6,3,0,4,8,0,0,5,2] [] [] t99068 = true := by
  decide +kernel
def t99067 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99067_ok : checkTreeNode 12 85 11 [1,0,6,3,0,4,8,0,0,5,2] [10] [] t99067 = true := by
  decide +kernel
def t61162 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t61162_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,8,9,6,5,2] [] [] t61162 = true := by
  decide +kernel
def t61161 : CertTree := (.conflictDup 4 6 8 11)
theorem t61161_ok : checkTreeNode 12 85 10 [1,0,0,3,9,4,8,0,6,5,2] [] [] t61161 = true := by
  decide +kernel
def t61160 : CertTree := (.conflictDup 2 4 5 7)
theorem t61160_ok : checkTreeNode 12 85 10 [1,0,9,3,0,4,8,0,6,5,2] [] [] t61160 = true := by
  decide +kernel
def t61159 : CertTree := (.advance 0 2 t99102)
theorem t61159_ok : checkTreeNode 12 85 10 [1,9,0,3,0,4,8,0,6,5,2] [] [] t61159 = true := by
  dsimp only [t61159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99102_ok]
  decide +kernel
def t61158 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t61158_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,8,0,6,5,2] [9] [] t61158 = true := by
  decide +kernel
def t61157 : CertTree := (.branch false t99097 [(2,t99098),(4,t99099),(6,t99100),(7,t99101)])
theorem t61157_ok : checkTreeNode 12 85 10 [1,8,0,3,0,4,0,0,6,5,2] [] [] t61157 = true := by
  dsimp only [t61157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99097_ok,t99098_ok,t99099_ok,t99100_ok,t99101_ok]
  decide +kernel
def t61156 : CertTree := (.conflictDup 6 8 8 10)
theorem t61156_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,8,6,9,5,2] [] [] t61156 = true := by
  decide +kernel
def t61155 : CertTree := (.conflictDup 3 5 5 7)
theorem t61155_ok : checkTreeNode 12 85 10 [1,0,0,3,9,4,8,6,0,5,2] [] [] t61155 = true := by
  decide +kernel
def t61154 : CertTree := (.conflictDup 2 4 5 7)
theorem t61154_ok : checkTreeNode 12 85 10 [1,0,9,3,0,4,8,6,0,5,2] [] [] t61154 = true := by
  decide +kernel
def t61153 : CertTree := (.advance 0 2 t99096)
theorem t61153_ok : checkTreeNode 12 85 10 [1,9,0,3,0,4,8,6,0,5,2] [] [] t61153 = true := by
  dsimp only [t61153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99096_ok]
  decide +kernel
def t61152 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61152_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,8,6,0,5,2] [9] [] t61152 = true := by
  decide +kernel
def t61151 : CertTree := (.conflictDup 3 6 7 9)
theorem t61151_ok : checkTreeNode 12 85 10 [1,0,0,3,8,4,0,6,9,5,2] [] [] t61151 = true := by
  decide +kernel
def t61150 : CertTree := (.conflictDup 3 6 6 8)
theorem t61150_ok : checkTreeNode 12 85 10 [1,0,0,3,8,4,9,6,0,5,2] [] [] t61150 = true := by
  decide +kernel
def t61149 : CertTree := (.conflictDup 2 4 4 6)
theorem t61149_ok : checkTreeNode 12 85 10 [1,0,9,3,8,4,0,6,0,5,2] [] [] t61149 = true := by
  decide +kernel
def t61148 : CertTree := (.advance 0 2 t99095)
theorem t61148_ok : checkTreeNode 12 85 10 [1,9,0,3,8,4,0,6,0,5,2] [] [] t61148 = true := by
  dsimp only [t61148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99095_ok]
  decide +kernel
def t61147 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61147_ok : checkTreeNode 12 85 10 [1,0,0,3,8,4,0,6,0,5,2] [9] [] t61147 = true := by
  decide +kernel
def t61146 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61146_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,0,6,9,5,2] [] [] t61146 = true := by
  decide +kernel
def t61145 : CertTree := (.branch false t99091 [(1,t99092),(4,t99093),(8,t99094)])
theorem t61145_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,9,6,0,5,2] [] [] t61145 = true := by
  dsimp only [t61145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99091_ok,t99092_ok,t99093_ok,t99094_ok]
  decide +kernel
def t61144 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61144_ok : checkTreeNode 12 85 10 [1,0,8,3,9,4,0,6,0,5,2] [] [] t61144 = true := by
  decide +kernel
def t61143 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t61143_ok : checkTreeNode 12 85 10 [1,9,8,3,0,4,0,6,0,5,2] [] [] t61143 = true := by
  decide +kernel
def t61142 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61142_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,0,6,0,5,2] [9] [] t61142 = true := by
  decide +kernel
def t61141 : CertTree := (.branch false t99086 [(2,t99087),(4,t99088),(6,t99089),(8,t99090)])
theorem t61141_ok : checkTreeNode 12 85 10 [1,8,0,3,0,4,0,6,0,5,2] [] [] t61141 = true := by
  dsimp only [t61141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99086_ok,t99087_ok,t99088_ok,t99089_ok,t99090_ok]
  decide +kernel
def t61140 : CertTree := (.conflictDup 6 8 8 11)
theorem t61140_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,6,9,8,5,2] [] [] t61140 = true := by
  decide +kernel
def t61139 : CertTree := (.conflictDup 4 6 8 10)
theorem t61139_ok : checkTreeNode 12 85 10 [1,0,0,3,9,4,6,0,8,5,2] [] [] t61139 = true := by
  decide +kernel
def t61138 : CertTree := (.advance 5 7 t99085)
theorem t61138_ok : checkTreeNode 12 85 10 [1,0,9,3,0,4,6,0,8,5,2] [] [] t61138 = true := by
  dsimp only [t61138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99085_ok]
  decide +kernel
def t61137 : CertTree := (.conflictDup 0 2 5 7)
theorem t61137_ok : checkTreeNode 12 85 10 [1,9,0,3,0,4,6,0,8,5,2] [] [] t61137 = true := by
  decide +kernel
def t61136 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t61136_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,6,0,8,5,2] [9] [] t61136 = true := by
  decide +kernel
def t61135 : CertTree := (.conflictDup 6 8 8 10)
theorem t61135_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,6,8,9,5,2] [] [] t61135 = true := by
  decide +kernel
def t61134 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t61134_ok : checkTreeNode 12 85 10 [1,0,0,3,9,4,6,8,0,5,2] [] [] t61134 = true := by
  decide +kernel
def t61133 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t61133_ok : checkTreeNode 12 85 10 [1,0,9,3,0,4,6,8,0,5,2] [] [] t61133 = true := by
  decide +kernel
def t61132 : CertTree := (.conflictDup 0 2 5 7)
theorem t61132_ok : checkTreeNode 12 85 10 [1,9,0,3,0,4,6,8,0,5,2] [] [] t61132 = true := by
  decide +kernel
def t61131 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61131_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,6,8,0,5,2] [9] [] t61131 = true := by
  decide +kernel
def t61130 : CertTree := (.advance 5 7 t99084)
theorem t61130_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,6,0,9,5,2] [] [] t61130 = true := by
  dsimp only [t61130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99084_ok]
  decide +kernel
def t61129 : CertTree := (.advance 5 7 t99083)
theorem t61129_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,6,9,0,5,2] [] [] t61129 = true := by
  dsimp only [t61129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99083_ok]
  decide +kernel
def t61128 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t61128_ok : checkTreeNode 12 85 10 [1,0,8,3,9,4,6,0,0,5,2] [] [] t61128 = true := by
  decide +kernel
def t61127 : CertTree := (.conflictDup 0 2 5 7)
theorem t61127_ok : checkTreeNode 12 85 10 [1,9,8,3,0,4,6,0,0,5,2] [] [] t61127 = true := by
  decide +kernel
def t61126 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61126_ok : checkTreeNode 12 85 10 [1,0,8,3,0,4,6,0,0,5,2] [9] [] t61126 = true := by
  decide +kernel
def t61125 : CertTree := (.advance 5 7 t99082)
theorem t61125_ok : checkTreeNode 12 85 10 [1,8,0,3,0,4,6,0,0,5,2] [] [] t61125 = true := by
  dsimp only [t61125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99082_ok]
  decide +kernel
def t61124 : CertTree := (.branch false t99077 [(1,t99078),(4,t99079),(6,t99080),(7,t99081)])
theorem t61124_ok : checkTreeNode 12 85 10 [1,0,6,3,0,4,0,0,8,5,2] [] [] t61124 = true := by
  dsimp only [t61124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99077_ok,t99078_ok,t99079_ok,t99080_ok,t99081_ok]
  decide +kernel
def t61123 : CertTree := (.branch false t99072 [(1,t99073),(4,t99074),(6,t99075),(8,t99076)])
theorem t61123_ok : checkTreeNode 12 85 10 [1,0,6,3,0,4,0,8,0,5,2] [] [] t61123 = true := by
  dsimp only [t61123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99072_ok,t99073_ok,t99074_ok,t99075_ok,t99076_ok]
  decide +kernel
def t61122 : CertTree := (.branch false t99067 [(1,t99068),(4,t99069),(7,t99070),(8,t99071)])
theorem t61122_ok : checkTreeNode 12 85 10 [1,0,6,3,0,4,8,0,0,5,2] [] [] t61122 = true := by
  dsimp only [t61122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99067_ok,t99068_ok,t99069_ok,t99070_ok,t99071_ok]
  decide +kernel
def t32439 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32439_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,8,6,5,2] [] [] t32439 = true := by
  decide +kernel
def t32438 : CertTree := (.branch false t61158 [(1,t61159),(2,t61160),(4,t61161),(7,t61162)])
theorem t32438_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,8,0,6,5,2] [] [] t32438 = true := by
  dsimp only [t32438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61158_ok,t61159_ok,t61160_ok,t61161_ok,t61162_ok]
  decide +kernel
def t32437 : CertTree := (.conflictDup 3 5 8 10)
theorem t32437_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,0,0,6,5,2] [] [] t32437 = true := by
  decide +kernel
def t32436 : CertTree := (.conflictDup 2 4 8 10)
theorem t32436_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,0,0,6,5,2] [] [] t32436 = true := by
  decide +kernel
def t32435 : CertTree := (.advance 0 2 t61157)
theorem t32435_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,0,0,6,5,2] [] [] t32435 = true := by
  dsimp only [t32435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61157_ok]
  decide +kernel
def t32434 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32434_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,0,6,5,2] [8] [] t32434 = true := by
  decide +kernel
def t32433 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32433_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,6,8,5,2] [] [] t32433 = true := by
  decide +kernel
def t32432 : CertTree := (.branch false t61152 [(1,t61153),(2,t61154),(4,t61155),(8,t61156)])
theorem t32432_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,8,6,0,5,2] [] [] t32432 = true := by
  dsimp only [t32432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61152_ok,t61153_ok,t61154_ok,t61155_ok,t61156_ok]
  decide +kernel
def t32431 : CertTree := (.branch false t61147 [(1,t61148),(2,t61149),(6,t61150),(8,t61151)])
theorem t32431_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,0,6,0,5,2] [] [] t32431 = true := by
  dsimp only [t32431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61147_ok,t61148_ok,t61149_ok,t61150_ok,t61151_ok]
  decide +kernel
def t32430 : CertTree := (.branch false t61142 [(1,t61143),(4,t61144),(6,t61145),(8,t61146)])
theorem t32430_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,0,6,0,5,2] [] [] t32430 = true := by
  dsimp only [t32430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61142_ok,t61143_ok,t61144_ok,t61145_ok,t61146_ok]
  decide +kernel
def t32429 : CertTree := (.advance 0 2 t61141)
theorem t32429_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,0,6,0,5,2] [] [] t32429 = true := by
  dsimp only [t32429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61141_ok]
  decide +kernel
def t32428 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t32428_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,6,0,5,2] [8] [] t32428 = true := by
  decide +kernel
def t32427 : CertTree := (.branch false t61136 [(1,t61137),(2,t61138),(4,t61139),(7,t61140)])
theorem t32427_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,0,8,5,2] [] [] t32427 = true := by
  dsimp only [t32427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61136_ok,t61137_ok,t61138_ok,t61139_ok,t61140_ok]
  decide +kernel
def t32426 : CertTree := (.branch false t61131 [(1,t61132),(2,t61133),(4,t61134),(8,t61135)])
theorem t32426_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,8,0,5,2] [] [] t32426 = true := by
  dsimp only [t32426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61131_ok,t61132_ok,t61133_ok,t61134_ok,t61135_ok]
  decide +kernel
def t32425 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t32425_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,6,0,0,5,2] [] [] t32425 = true := by
  decide +kernel
def t32424 : CertTree := (.branch false t61126 [(1,t61127),(4,t61128),(7,t61129),(8,t61130)])
theorem t32424_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,6,0,0,5,2] [] [] t32424 = true := by
  dsimp only [t32424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61126_ok,t61127_ok,t61128_ok,t61129_ok,t61130_ok]
  decide +kernel
def t32423 : CertTree := (.advance 0 2 t61125)
theorem t32423_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,6,0,0,5,2] [] [] t32423 = true := by
  dsimp only [t32423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61125_ok]
  decide +kernel
def t32422 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32422_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,0,0,5,2] [8] [] t32422 = true := by
  decide +kernel
def t32421 : CertTree := (.advance 2 4 t61124)
theorem t32421_ok : checkTreeNode 12 85 9 [1,0,6,3,0,4,0,0,8,5,2] [] [] t32421 = true := by
  dsimp only [t32421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61124_ok]
  decide +kernel
def t32420 : CertTree := (.advance 2 4 t61123)
theorem t32420_ok : checkTreeNode 12 85 9 [1,0,6,3,0,4,0,8,0,5,2] [] [] t32420 = true := by
  dsimp only [t32420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61123_ok]
  decide +kernel
def t32419 : CertTree := (.advance 2 4 t61122)
theorem t32419_ok : checkTreeNode 12 85 9 [1,0,6,3,0,4,8,0,0,5,2] [] [] t32419 = true := by
  dsimp only [t32419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61122_ok]
  decide +kernel
def t32418 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32418_ok : checkTreeNode 12 85 9 [1,0,6,3,8,4,0,0,0,5,2] [] [] t32418 = true := by
  decide +kernel
def t32417 : CertTree := (.conflictDup 0 2 2 4)
theorem t32417_ok : checkTreeNode 12 85 9 [1,8,6,3,0,4,0,0,0,5,2] [] [] t32417 = true := by
  decide +kernel
def t32416 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32416_ok : checkTreeNode 12 85 9 [1,0,6,3,0,4,0,0,0,5,2] [8] [] t32416 = true := by
  decide +kernel
def t16244 : CertTree := (.branch false t32434 [(1,t32435),(2,t32436),(4,t32437),(6,t32438),(7,t32439)])
theorem t16244_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,0,6,5,2] [] [] t16244 = true := by
  dsimp only [t16244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32434_ok,t32435_ok,t32436_ok,t32437_ok,t32438_ok,t32439_ok]
  decide +kernel
def t16243 : CertTree := (.branch false t32428 [(1,t32429),(2,t32430),(4,t32431),(6,t32432),(8,t32433)])
theorem t16243_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,6,0,5,2] [] [] t16243 = true := by
  dsimp only [t16243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32428_ok,t32429_ok,t32430_ok,t32431_ok,t32432_ok,t32433_ok]
  decide +kernel
def t16242 : CertTree := (.branch false t32422 [(1,t32423),(2,t32424),(4,t32425),(7,t32426),(8,t32427)])
theorem t16242_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,6,0,0,5,2] [] [] t16242 = true := by
  dsimp only [t16242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32422_ok,t32423_ok,t32424_ok,t32425_ok,t32426_ok,t32427_ok]
  decide +kernel
def t16241 : CertTree := (.branch false t32416 [(1,t32417),(4,t32418),(6,t32419),(7,t32420),(8,t32421)])
theorem t16241_ok : checkTreeNode 12 85 8 [1,0,6,3,0,4,0,0,0,5,2] [] [] t16241 = true := by
  dsimp only [t16241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32416_ok,t32417_ok,t32418_ok,t32419_ok,t32420_ok,t32421_ok]
  decide +kernel
def t7496 : CertTree := (.advance 9 11 t16244)
theorem t7496_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,6,5,2] [] [] t7496 = true := by
  dsimp only [t7496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16244_ok]
  decide +kernel
def t7495 : CertTree := (.advance 9 11 t16243)
theorem t7495_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,6,0,5,2] [] [] t7495 = true := by
  dsimp only [t7495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16243_ok]
  decide +kernel
def t7494 : CertTree := (.advance 9 11 t16242)
theorem t7494_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,6,0,0,5,2] [] [] t7494 = true := by
  dsimp only [t7494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16242_ok]
  decide +kernel
def t7493 : CertTree := (.dual 9998 [(208,p 0x175d72ce612728839079a3082),(417,p 0x175d320e61072883906962882),(208,p 0x175d120e61072873906922082),(730,p 0x5d13c739848a1082),(937,p 0x1321080a1082)] [])
theorem t7493_ok : checkTreeNode 12 85 7 [1,0,0,3,6,4,0,0,0,5,2] [] [] t7493 = true := by
  decide +kernel
def t7492 : CertTree := (.advance 9 11 t16241)
theorem t7492_ok : checkTreeNode 12 85 7 [1,0,6,3,0,4,0,0,0,5,2] [] [] t7492 = true := by
  dsimp only [t7492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16241_ok]
  decide +kernel
def t7491 : CertTree := (.conflictDup 0 2 9 11)
theorem t7491_ok : checkTreeNode 12 85 7 [1,6,0,3,0,4,0,0,0,5,2] [] [] t7491 = true := by
  decide +kernel
def t7490 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t7490_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,0,5,2] [6] [] t7490 = true := by
  decide +kernel
def t2921 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t2921_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,0,0,2] [5] [] t2921 = true := by
  decide +kernel
def t2920 : CertTree := (.branch false t7490 [(1,t7491),(2,t7492),(4,t7493),(6,t7494),(7,t7495),(8,t7496)])
theorem t2920_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,0,5,2] [] [] t2920 = true := by
  dsimp only [t2920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7490_ok,t7491_ok,t7492_ok,t7493_ok,t7494_ok,t7495_ok,t7496_ok]
  decide +kernel
end Pure12L85
