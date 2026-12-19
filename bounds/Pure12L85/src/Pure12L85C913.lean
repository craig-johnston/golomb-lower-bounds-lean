import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208395 : CertTree := (.conflictDup 1 3 8 11)
theorem t208395_ok : checkTreeNode 12 85 16 [1,5,15,10,2,9,8,14,13,3,4] [] [] t208395 = true := by
  decide +kernel
def t208394 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208394_ok : checkTreeNode 12 85 16 [1,5,0,10,2,9,8,14,13,3,4] [15] [] t208394 = true := by
  decide +kernel
def t202130 : CertTree := (.conflictDup 4 6 8 11)
theorem t202130_ok : checkTreeNode 12 85 15 [1,5,0,11,2,14,10,8,9,3,4] [] [] t202130 = true := by
  decide +kernel
def t202129 : CertTree := (.conflictDup 0 3 7 10)
theorem t202129_ok : checkTreeNode 12 85 15 [1,5,14,11,2,0,10,8,9,3,4] [] [] t202129 = true := by
  decide +kernel
def t202128 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202128_ok : checkTreeNode 12 85 15 [1,5,0,11,2,0,10,8,9,3,4] [14] [] t202128 = true := by
  decide +kernel
def t202127 : CertTree := (.conflictDup 4 7 8 11)
theorem t202127_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,9,8,14,3,4] [] [] t202127 = true := by
  decide +kernel
def t202126 : CertTree := (.conflictDup 2 5 5 8)
theorem t202126_ok : checkTreeNode 12 85 15 [1,5,14,11,2,10,9,8,0,3,4] [] [] t202126 = true := by
  decide +kernel
def t202125 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202125_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,9,8,0,3,4] [14] [] t202125 = true := by
  decide +kernel
def t202124 : CertTree := (.conflictDup 6 8 8 10)
theorem t202124_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,9,8,14,3,4] [] [] t202124 = true := by
  decide +kernel
def t202123 : CertTree := (.conflictDup 0 3 5 7)
theorem t202123_ok : checkTreeNode 12 85 15 [1,5,14,10,2,11,9,8,0,3,4] [] [] t202123 = true := by
  decide +kernel
def t202122 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202122_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,9,8,0,3,4] [14] [] t202122 = true := by
  decide +kernel
def t202121 : CertTree := (.conflictDup 3 6 8 11)
theorem t202121_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,0,8,14,3,4] [] [] t202121 = true := by
  decide +kernel
def t202120 : CertTree := (.conflictDup 0 5 5 8)
theorem t202120_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,14,8,0,3,4] [] [] t202120 = true := by
  decide +kernel
def t202119 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202119_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,0,8,0,3,4] [14] [] t202119 = true := by
  decide +kernel
def t202118 : CertTree := (.conflictDup 3 6 7 11)
theorem t202118_ok : checkTreeNode 12 85 15 [1,5,0,9,2,14,12,8,10,3,4] [] [] t202118 = true := by
  decide +kernel
def t202117 : CertTree := (.conflictDup 2 5 7 11)
theorem t202117_ok : checkTreeNode 12 85 15 [1,5,14,9,2,0,12,8,10,3,4] [] [] t202117 = true := by
  decide +kernel
def t202116 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202116_ok : checkTreeNode 12 85 15 [1,5,0,9,2,0,12,8,10,3,4] [14] [] t202116 = true := by
  decide +kernel
def t202115 : CertTree := (.conflictDup 4 6 8 11)
theorem t202115_ok : checkTreeNode 12 85 15 [1,5,0,11,2,14,8,10,9,3,4] [] [] t202115 = true := by
  decide +kernel
def t202114 : CertTree := (.conflictDup 1 3 7 9)
theorem t202114_ok : checkTreeNode 12 85 15 [1,5,14,11,2,0,8,10,9,3,4] [] [] t202114 = true := by
  decide +kernel
def t202113 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202113_ok : checkTreeNode 12 85 15 [1,5,0,11,2,0,8,10,9,3,4] [14] [] t202113 = true := by
  decide +kernel
def t202112 : CertTree := (.conflictDup 6 8 8 10)
theorem t202112_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,8,9,14,3,4] [] [] t202112 = true := by
  decide +kernel
def t202111 : CertTree := (.conflictDup 2 5 5 8)
theorem t202111_ok : checkTreeNode 12 85 15 [1,5,14,11,2,10,8,9,0,3,4] [] [] t202111 = true := by
  decide +kernel
def t202110 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202110_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,8,9,0,3,4] [14] [] t202110 = true := by
  decide +kernel
def t202109 : CertTree := (.conflictDup 4 7 8 11)
theorem t202109_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,8,9,14,3,4] [] [] t202109 = true := by
  decide +kernel
def t202108 : CertTree := (.conflictDup 1 3 5 7)
theorem t202108_ok : checkTreeNode 12 85 15 [1,5,14,10,2,11,8,9,0,3,4] [] [] t202108 = true := by
  decide +kernel
def t202107 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202107_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,8,9,0,3,4] [14] [] t202107 = true := by
  decide +kernel
def t202106 : CertTree := (.branch false t208394 [(2,t208395)])
theorem t202106_ok : checkTreeNode 12 85 15 [1,5,0,10,2,9,8,14,13,3,4] [] [] t202106 = true := by
  dsimp only [t202106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208394_ok,t208395_ok]
  decide +kernel
def t202105 : CertTree := (.conflictDup 0 3 8 11)
theorem t202105_ok : checkTreeNode 12 85 15 [1,5,14,10,2,9,8,0,13,3,4] [] [] t202105 = true := by
  decide +kernel
def t202104 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202104_ok : checkTreeNode 12 85 15 [1,5,0,10,2,9,8,0,13,3,4] [14] [] t202104 = true := by
  decide +kernel
def t202103 : CertTree := (.conflictDup 3 6 7 10)
theorem t202103_ok : checkTreeNode 12 85 15 [1,5,0,9,2,14,8,12,10,3,4] [] [] t202103 = true := by
  decide +kernel
def t202102 : CertTree := (.conflictDup 0 4 7 11)
theorem t202102_ok : checkTreeNode 12 85 15 [1,5,14,9,2,0,8,12,10,3,4] [] [] t202102 = true := by
  decide +kernel
def t202101 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202101_ok : checkTreeNode 12 85 15 [1,5,0,9,2,0,8,12,10,3,4] [14] [] t202101 = true := by
  decide +kernel
def t188003 : CertTree := (.conflictDup 4 6 8 11)
theorem t188003_ok : checkTreeNode 12 85 14 [1,5,0,12,2,13,9,10,8,3,4] [] [] t188003 = true := by
  decide +kernel
def t188002 : CertTree := (.conflictDup 2 4 7 11)
theorem t188002_ok : checkTreeNode 12 85 14 [1,5,13,12,2,0,9,10,8,3,4] [] [] t188002 = true := by
  decide +kernel
def t188001 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188001_ok : checkTreeNode 12 85 14 [1,5,0,12,2,0,9,10,8,3,4] [13] [] t188001 = true := by
  decide +kernel
def t188000 : CertTree := (.branch false t202128 [(2,t202129),(5,t202130)])
theorem t188000_ok : checkTreeNode 12 85 14 [1,5,0,11,2,0,10,8,9,3,4] [] [] t188000 = true := by
  dsimp only [t188000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202128_ok,t202129_ok,t202130_ok]
  decide +kernel
def t187999 : CertTree := (.branch false t202125 [(2,t202126),(8,t202127)])
theorem t187999_ok : checkTreeNode 12 85 14 [1,5,0,11,2,10,9,8,0,3,4] [] [] t187999 = true := by
  dsimp only [t187999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202125_ok,t202126_ok,t202127_ok]
  decide +kernel
def t187998 : CertTree := (.conflictDup 5 7 7 10)
theorem t187998_ok : checkTreeNode 12 85 14 [1,5,0,10,2,13,9,8,11,3,4] [] [] t187998 = true := by
  decide +kernel
def t187997 : CertTree := (.conflictDup 1 3 8 11)
theorem t187997_ok : checkTreeNode 12 85 14 [1,5,13,10,2,0,9,8,11,3,4] [] [] t187997 = true := by
  decide +kernel
def t187996 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187996_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,9,8,11,3,4] [13] [] t187996 = true := by
  decide +kernel
def t187995 : CertTree := (.branch false t202122 [(2,t202123),(8,t202124)])
theorem t187995_ok : checkTreeNode 12 85 14 [1,5,0,10,2,11,9,8,0,3,4] [] [] t187995 = true := by
  dsimp only [t187995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202122_ok,t202123_ok,t202124_ok]
  decide +kernel
def t187994 : CertTree := (.conflictDup 4 7 7 9)
theorem t187994_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,10,8,13,3,4] [] [] t187994 = true := by
  decide +kernel
def t187993 : CertTree := (.conflictDup 1 3 6 8)
theorem t187993_ok : checkTreeNode 12 85 14 [1,5,13,12,2,9,10,8,0,3,4] [] [] t187993 = true := by
  decide +kernel
def t187992 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187992_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,10,8,0,3,4] [13] [] t187992 = true := by
  decide +kernel
def t187991 : CertTree := (.conflictDup 3 6 7 9)
theorem t187991_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,0,8,13,3,4] [] [] t187991 = true := by
  decide +kernel
def t187990 : CertTree := (.conflictDup 3 6 6 8)
theorem t187990_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,13,8,0,3,4] [] [] t187990 = true := by
  decide +kernel
def t187989 : CertTree := (.branch false t202119 [(6,t202120),(8,t202121)])
theorem t187989_ok : checkTreeNode 12 85 14 [1,5,13,10,2,9,0,8,0,3,4] [] [] t187989 = true := by
  dsimp only [t187989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202119_ok,t202120_ok,t202121_ok]
  decide +kernel
def t187988 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187988_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,0,8,0,3,4] [13] [] t187988 = true := by
  decide +kernel
def t187987 : CertTree := (.conflictDup 6 8 8 11)
theorem t187987_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,12,8,13,3,4] [] [] t187987 = true := by
  decide +kernel
def t187986 : CertTree := (.conflictDup 0 4 5 8)
theorem t187986_ok : checkTreeNode 12 85 14 [1,5,10,13,2,9,12,8,0,3,4] [] [] t187986 = true := by
  decide +kernel
def t187985 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187985_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,12,8,0,3,4] [13] [] t187985 = true := by
  decide +kernel
def t187984 : CertTree := (.branch false t202116 [(2,t202117),(5,t202118)])
theorem t187984_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,12,8,10,3,4] [] [] t187984 = true := by
  dsimp only [t187984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202116_ok,t202117_ok,t202118_ok]
  decide +kernel
def t187983 : CertTree := (.conflictDup 4 6 8 10)
theorem t187983_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,10,8,12,3,4] [] [] t187983 = true := by
  decide +kernel
def t187982 : CertTree := (.conflictDup 0 3 8 11)
theorem t187982_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,10,8,12,3,4] [] [] t187982 = true := by
  decide +kernel
def t187981 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187981_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,10,8,12,3,4] [13] [] t187981 = true := by
  decide +kernel
def t187980 : CertTree := (.conflictDup 4 7 7 10)
theorem t187980_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,10,8,13,3,4] [] [] t187980 = true := by
  decide +kernel
def t187979 : CertTree := (.conflictDup 1 3 6 8)
theorem t187979_ok : checkTreeNode 12 85 14 [1,5,13,9,2,12,10,8,0,3,4] [] [] t187979 = true := by
  decide +kernel
def t187978 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187978_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,10,8,0,3,4] [13] [] t187978 = true := by
  decide +kernel
def t187977 : CertTree := (.conflictDup 3 6 7 9)
theorem t187977_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,0,8,13,3,4] [] [] t187977 = true := by
  decide +kernel
def t187976 : CertTree := (.conflictDup 3 6 6 8)
theorem t187976_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,13,8,0,3,4] [] [] t187976 = true := by
  decide +kernel
def t187975 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t187975_ok : checkTreeNode 12 85 14 [1,5,13,9,2,10,0,8,0,3,4] [] [] t187975 = true := by
  decide +kernel
def t187974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187974_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,0,8,0,3,4] [13] [] t187974 = true := by
  decide +kernel
def t187973 : CertTree := (.conflictDup 5 7 7 9)
theorem t187973_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,11,8,13,3,4] [] [] t187973 = true := by
  decide +kernel
def t187972 : CertTree := (.conflictDup 1 5 5 8)
theorem t187972_ok : checkTreeNode 12 85 14 [1,5,9,13,2,10,11,8,0,3,4] [] [] t187972 = true := by
  decide +kernel
def t187971 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187971_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,11,8,0,3,4] [13] [] t187971 = true := by
  decide +kernel
def t187970 : CertTree := (.branch false t202113 [(2,t202114),(5,t202115)])
theorem t187970_ok : checkTreeNode 12 85 14 [1,5,0,11,2,0,8,10,9,3,4] [] [] t187970 = true := by
  dsimp only [t187970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202113_ok,t202114_ok,t202115_ok]
  decide +kernel
def t187969 : CertTree := (.branch false t202110 [(2,t202111),(8,t202112)])
theorem t187969_ok : checkTreeNode 12 85 14 [1,5,0,11,2,10,8,9,0,3,4] [] [] t187969 = true := by
  dsimp only [t187969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202110_ok,t202111_ok,t202112_ok]
  decide +kernel
def t187968 : CertTree := (.conflictDup 4 7 7 10)
theorem t187968_ok : checkTreeNode 12 85 14 [1,5,0,10,2,13,8,9,11,3,4] [] [] t187968 = true := by
  decide +kernel
def t187967 : CertTree := (.conflictDup 1 3 8 11)
theorem t187967_ok : checkTreeNode 12 85 14 [1,5,13,10,2,0,8,9,11,3,4] [] [] t187967 = true := by
  decide +kernel
def t187966 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187966_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,8,9,11,3,4] [13] [] t187966 = true := by
  decide +kernel
def t187965 : CertTree := (.branch false t202107 [(2,t202108),(8,t202109)])
theorem t187965_ok : checkTreeNode 12 85 14 [1,5,0,10,2,11,8,9,0,3,4] [] [] t187965 = true := by
  dsimp only [t187965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202107_ok,t202108_ok,t202109_ok]
  decide +kernel
def t187964 : CertTree := (.conflictDup 3 6 7 9)
theorem t187964_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,8,10,13,3,4] [] [] t187964 = true := by
  decide +kernel
def t187963 : CertTree := (.conflictDup 1 3 6 8)
theorem t187963_ok : checkTreeNode 12 85 14 [1,5,13,12,2,9,8,10,0,3,4] [] [] t187963 = true := by
  decide +kernel
def t187962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187962_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,8,10,0,3,4] [13] [] t187962 = true := by
  decide +kernel
def t187961 : CertTree := (.branch false t202104 [(2,t202105),(7,t202106)])
theorem t187961_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,0,13,3,4] [] [] t187961 = true := by
  dsimp only [t187961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202104_ok,t202105_ok,t202106_ok]
  decide +kernel
def t187960 : CertTree := (.conflictDup 3 6 6 8)
theorem t187960_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,13,0,3,4] [] [] t187960 = true := by
  decide +kernel
def t187959 : CertTree := (.conflictDup 0 3 4 7)
theorem t187959_ok : checkTreeNode 12 85 14 [1,5,13,10,2,9,8,0,0,3,4] [] [] t187959 = true := by
  decide +kernel
def t187958 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t187958_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,0,0,3,4] [13] [] t187958 = true := by
  decide +kernel
def t187957 : CertTree := (.branch false t202101 [(2,t202102),(5,t202103)])
theorem t187957_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,8,12,10,3,4] [] [] t187957 = true := by
  dsimp only [t187957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202101_ok,t202102_ok,t202103_ok]
  decide +kernel
def t187956 : CertTree := (.conflictDup 4 6 8 10)
theorem t187956_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,8,10,12,3,4] [] [] t187956 = true := by
  decide +kernel
def t187955 : CertTree := (.conflictDup 0 3 8 11)
theorem t187955_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,8,10,12,3,4] [] [] t187955 = true := by
  decide +kernel
def t187954 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187954_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,8,10,12,3,4] [13] [] t187954 = true := by
  decide +kernel
def t187953 : CertTree := (.conflictDup 5 7 8 11)
theorem t187953_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,8,10,13,3,4] [] [] t187953 = true := by
  decide +kernel
def t187952 : CertTree := (.conflictDup 1 3 6 8)
theorem t187952_ok : checkTreeNode 12 85 14 [1,5,13,9,2,12,8,10,0,3,4] [] [] t187952 = true := by
  decide +kernel
def t187951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187951_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,8,10,0,3,4] [13] [] t187951 = true := by
  decide +kernel
def t187950 : CertTree := (.conflictDup 4 7 8 11)
theorem t187950_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,0,13,3,4] [] [] t187950 = true := by
  decide +kernel
def t187949 : CertTree := (.conflictDup 3 6 6 8)
theorem t187949_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,13,0,3,4] [] [] t187949 = true := by
  decide +kernel
def t187948 : CertTree := (.conflictDup 1 3 5 7)
theorem t187948_ok : checkTreeNode 12 85 14 [1,5,13,9,2,10,8,0,0,3,4] [] [] t187948 = true := by
  decide +kernel
def t187947 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t187947_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,0,0,3,4] [13] [] t187947 = true := by
  decide +kernel
def t187946 : CertTree := (.conflictDup 4 7 8 11)
theorem t187946_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,8,11,13,3,4] [] [] t187946 = true := by
  decide +kernel
def t187945 : CertTree := (.conflictDup 1 5 5 8)
theorem t187945_ok : checkTreeNode 12 85 14 [1,5,9,13,2,10,8,11,0,3,4] [] [] t187945 = true := by
  decide +kernel
def t187944 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187944_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,8,11,0,3,4] [13] [] t187944 = true := by
  decide +kernel
def t160752 : CertTree := (.conflictDup 5 7 7 10)
theorem t160752_ok : checkTreeNode 12 85 13 [1,5,0,0,2,12,9,10,8,3,4] [] [] t160752 = true := by
  decide +kernel
def t160751 : CertTree := (.branch false t188001 [(2,t188002),(5,t188003)])
theorem t160751_ok : checkTreeNode 12 85 13 [1,5,0,12,2,0,9,10,8,3,4] [] [] t160751 = true := by
  dsimp only [t160751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188001_ok,t188002_ok,t188003_ok]
  decide +kernel
def t160750 : CertTree := (.conflictDup 0 3 7 9)
theorem t160750_ok : checkTreeNode 12 85 13 [1,5,12,0,2,0,9,10,8,3,4] [] [] t160750 = true := by
  decide +kernel
def t160749 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t160749_ok : checkTreeNode 12 85 13 [1,5,0,0,2,0,9,10,8,3,4] [12] [] t160749 = true := by
  decide +kernel
def t160748 : CertTree := (.advance 3 5 t188000)
theorem t160748_ok : checkTreeNode 12 85 13 [1,5,0,11,2,0,10,8,9,3,4] [] [] t160748 = true := by
  dsimp only [t160748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188000_ok]
  decide +kernel
def t160747 : CertTree := (.advance 3 5 t187999)
theorem t160747_ok : checkTreeNode 12 85 13 [1,5,0,11,2,10,9,8,0,3,4] [] [] t160747 = true := by
  dsimp only [t160747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187999_ok]
  decide +kernel
def t160746 : CertTree := (.branch false t187996 [(2,t187997),(5,t187998)])
theorem t160746_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,9,8,11,3,4] [] [] t160746 = true := by
  dsimp only [t160746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187996_ok,t187997_ok,t187998_ok]
  decide +kernel
def t160745 : CertTree := (.advance 4 6 t187995)
theorem t160745_ok : checkTreeNode 12 85 13 [1,5,0,10,2,11,9,8,0,3,4] [] [] t160745 = true := by
  dsimp only [t160745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187995_ok]
  decide +kernel
def t160744 : CertTree := (.conflictDup 4 6 8 10)
theorem t160744_ok : checkTreeNode 12 85 13 [1,5,10,0,2,12,9,8,11,3,4] [] [] t160744 = true := by
  decide +kernel
def t160743 : CertTree := (.conflictDup 3 5 8 10)
theorem t160743_ok : checkTreeNode 12 85 13 [1,5,10,12,2,0,9,8,11,3,4] [] [] t160743 = true := by
  decide +kernel
def t160742 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160742_ok : checkTreeNode 12 85 13 [1,5,10,0,2,0,9,8,11,3,4] [12] [] t160742 = true := by
  decide +kernel
def t160741 : CertTree := (.conflictDup 1 3 8 10)
theorem t160741_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,9,8,12,3,4] [] [] t160741 = true := by
  decide +kernel
def t160740 : CertTree := (.conflictDup 0 4 5 8)
theorem t160740_ok : checkTreeNode 12 85 13 [1,5,10,12,2,11,9,8,0,3,4] [] [] t160740 = true := by
  decide +kernel
def t160739 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t160739_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,9,8,0,3,4] [12] [] t160739 = true := by
  decide +kernel
def t160738 : CertTree := (.conflictDup 1 3 8 10)
theorem t160738_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,9,8,12,3,4] [] [] t160738 = true := by
  decide +kernel
def t160737 : CertTree := (.conflictDup 0 5 5 8)
theorem t160737_ok : checkTreeNode 12 85 13 [1,5,10,11,2,12,9,8,0,3,4] [] [] t160737 = true := by
  decide +kernel
def t160736 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t160736_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,9,8,0,3,4] [12] [] t160736 = true := by
  decide +kernel
def t160735 : CertTree := (.conflictDup 5 7 7 10)
theorem t160735_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,12,8,10,3,4] [] [] t160735 = true := by
  decide +kernel
def t160734 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160734_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,0,8,10,3,4] [] [] t160734 = true := by
  decide +kernel
def t160733 : CertTree := (.conflictDup 1 3 8 11)
theorem t160733_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,0,8,10,3,4] [] [] t160733 = true := by
  decide +kernel
def t160732 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160732_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,0,8,10,3,4] [12] [] t160732 = true := by
  decide +kernel
def t160731 : CertTree := (.conflictDup 5 7 8 11)
theorem t160731_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,10,8,12,3,4] [] [] t160731 = true := by
  decide +kernel
def t160730 : CertTree := (.branch false t187992 [(2,t187993),(8,t187994)])
theorem t160730_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,10,8,0,3,4] [] [] t160730 = true := by
  dsimp only [t160730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187992_ok,t187993_ok,t187994_ok]
  decide +kernel
def t160729 : CertTree := (.conflictDup 0 3 6 8)
theorem t160729_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,10,8,0,3,4] [] [] t160729 = true := by
  decide +kernel
def t160728 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160728_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,10,8,0,3,4] [12] [] t160728 = true := by
  decide +kernel
def t160727 : CertTree := (.branch false t187988 [(2,t187989),(6,t187990),(8,t187991)])
theorem t160727_ok : checkTreeNode 12 85 13 [1,5,0,10,2,9,0,8,0,3,4] [] [] t160727 = true := by
  dsimp only [t160727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187988_ok,t187989_ok,t187990_ok,t187991_ok]
  decide +kernel
def t160726 : CertTree := (.conflictDup 1 3 8 10)
theorem t160726_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,0,8,12,3,4] [] [] t160726 = true := by
  decide +kernel
def t160725 : CertTree := (.branch false t187985 [(3,t187986),(8,t187987)])
theorem t160725_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,12,8,0,3,4] [] [] t160725 = true := by
  dsimp only [t160725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187985_ok,t187986_ok,t187987_ok]
  decide +kernel
def t160724 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t160724_ok : checkTreeNode 12 85 13 [1,5,10,12,2,9,0,8,0,3,4] [] [] t160724 = true := by
  decide +kernel
def t160723 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160723_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,0,8,0,3,4] [12] [] t160723 = true := by
  decide +kernel
def t160722 : CertTree := (.advance 8 10 t187984)
theorem t160722_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,12,8,10,3,4] [] [] t160722 = true := by
  dsimp only [t160722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187984_ok]
  decide +kernel
def t160721 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160721_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,0,8,10,3,4] [] [] t160721 = true := by
  decide +kernel
def t160720 : CertTree := (.conflictDup 1 3 8 11)
theorem t160720_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,0,8,10,3,4] [] [] t160720 = true := by
  decide +kernel
def t160719 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160719_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,0,8,10,3,4] [12] [] t160719 = true := by
  decide +kernel
def t160718 : CertTree := (.branch false t187981 [(2,t187982),(5,t187983)])
theorem t160718_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,10,8,12,3,4] [] [] t160718 = true := by
  dsimp only [t160718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187981_ok,t187982_ok,t187983_ok]
  decide +kernel
def t160717 : CertTree := (.branch false t187978 [(2,t187979),(8,t187980)])
theorem t160717_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,10,8,0,3,4] [] [] t160717 = true := by
  dsimp only [t160717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187978_ok,t187979_ok,t187980_ok]
  decide +kernel
def t160716 : CertTree := (.conflictDup 0 3 6 8)
theorem t160716_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,10,8,0,3,4] [] [] t160716 = true := by
  decide +kernel
def t160715 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160715_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,10,8,0,3,4] [12] [] t160715 = true := by
  decide +kernel
def t160714 : CertTree := (.branch false t187974 [(2,t187975),(6,t187976),(8,t187977)])
theorem t160714_ok : checkTreeNode 12 85 13 [1,5,0,9,2,10,0,8,0,3,4] [] [] t160714 = true := by
  dsimp only [t160714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187974_ok,t187975_ok,t187976_ok,t187977_ok]
  decide +kernel
def t160713 : CertTree := (.conflictDup 0 3 8 10)
theorem t160713_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,10,8,12,3,4] [] [] t160713 = true := by
  decide +kernel
def t160712 : CertTree := (.conflictDup 0 5 5 8)
theorem t160712_ok : checkTreeNode 12 85 13 [1,5,9,12,2,11,10,8,0,3,4] [] [] t160712 = true := by
  decide +kernel
def t160711 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t160711_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,10,8,0,3,4] [12] [] t160711 = true := by
  decide +kernel
def t160710 : CertTree := (.branch false t187971 [(3,t187972),(8,t187973)])
theorem t160710_ok : checkTreeNode 12 85 13 [1,5,9,0,2,10,11,8,0,3,4] [] [] t160710 = true := by
  dsimp only [t160710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187971_ok,t187972_ok,t187973_ok]
  decide +kernel
def t160709 : CertTree := (.advance 3 5 t187970)
theorem t160709_ok : checkTreeNode 12 85 13 [1,5,0,11,2,0,8,10,9,3,4] [] [] t160709 = true := by
  dsimp only [t160709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187970_ok]
  decide +kernel
def t160708 : CertTree := (.advance 3 5 t187969)
theorem t160708_ok : checkTreeNode 12 85 13 [1,5,0,11,2,10,8,9,0,3,4] [] [] t160708 = true := by
  dsimp only [t160708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187969_ok]
  decide +kernel
def t160707 : CertTree := (.branch false t187966 [(2,t187967),(5,t187968)])
theorem t160707_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,8,9,11,3,4] [] [] t160707 = true := by
  dsimp only [t160707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187966_ok,t187967_ok,t187968_ok]
  decide +kernel
def t160706 : CertTree := (.advance 4 6 t187965)
theorem t160706_ok : checkTreeNode 12 85 13 [1,5,0,10,2,11,8,9,0,3,4] [] [] t160706 = true := by
  dsimp only [t160706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187965_ok]
  decide +kernel
def t160705 : CertTree := (.conflictDup 4 6 8 10)
theorem t160705_ok : checkTreeNode 12 85 13 [1,5,10,0,2,12,8,9,11,3,4] [] [] t160705 = true := by
  decide +kernel
def t160704 : CertTree := (.conflictDup 3 5 8 10)
theorem t160704_ok : checkTreeNode 12 85 13 [1,5,10,12,2,0,8,9,11,3,4] [] [] t160704 = true := by
  decide +kernel
def t160703 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160703_ok : checkTreeNode 12 85 13 [1,5,10,0,2,0,8,9,11,3,4] [12] [] t160703 = true := by
  decide +kernel
def t160702 : CertTree := (.conflictDup 5 7 8 11)
theorem t160702_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,8,9,12,3,4] [] [] t160702 = true := by
  decide +kernel
def t160701 : CertTree := (.conflictDup 0 4 5 8)
theorem t160701_ok : checkTreeNode 12 85 13 [1,5,10,12,2,11,8,9,0,3,4] [] [] t160701 = true := by
  decide +kernel
def t160700 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t160700_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,8,9,0,3,4] [12] [] t160700 = true := by
  decide +kernel
def t160699 : CertTree := (.conflictDup 1 3 8 10)
theorem t160699_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,8,9,12,3,4] [] [] t160699 = true := by
  decide +kernel
def t160698 : CertTree := (.conflictDup 0 5 5 8)
theorem t160698_ok : checkTreeNode 12 85 13 [1,5,10,11,2,12,8,9,0,3,4] [] [] t160698 = true := by
  decide +kernel
def t160697 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t160697_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,8,9,0,3,4] [12] [] t160697 = true := by
  decide +kernel
def t160696 : CertTree := (.conflictDup 4 7 8 11)
theorem t160696_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,8,10,12,3,4] [] [] t160696 = true := by
  decide +kernel
def t160695 : CertTree := (.branch false t187962 [(2,t187963),(8,t187964)])
theorem t160695_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,8,10,0,3,4] [] [] t160695 = true := by
  dsimp only [t160695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187962_ok,t187963_ok,t187964_ok]
  decide +kernel
def t160694 : CertTree := (.conflictDup 0 3 6 8)
theorem t160694_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,8,10,0,3,4] [] [] t160694 = true := by
  decide +kernel
def t160693 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160693_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,8,10,0,3,4] [12] [] t160693 = true := by
  decide +kernel
def t160692 : CertTree := (.branch false t187958 [(2,t187959),(7,t187960),(8,t187961)])
theorem t160692_ok : checkTreeNode 12 85 13 [1,5,0,10,2,9,8,0,0,3,4] [] [] t160692 = true := by
  dsimp only [t160692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187958_ok,t187959_ok,t187960_ok,t187961_ok]
  decide +kernel
def t160691 : CertTree := (.advance 8 10 t187957)
theorem t160691_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,12,10,3,4] [] [] t160691 = true := by
  dsimp only [t160691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187957_ok]
  decide +kernel
def t160690 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t160690_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,8,0,10,3,4] [] [] t160690 = true := by
  decide +kernel
def t160689 : CertTree := (.conflictDup 1 3 8 11)
theorem t160689_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,8,0,10,3,4] [] [] t160689 = true := by
  decide +kernel
def t160688 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160688_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,0,10,3,4] [12] [] t160688 = true := by
  decide +kernel
def t160687 : CertTree := (.branch false t187954 [(2,t187955),(5,t187956)])
theorem t160687_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,10,12,3,4] [] [] t160687 = true := by
  dsimp only [t160687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187954_ok,t187955_ok,t187956_ok]
  decide +kernel
def t160686 : CertTree := (.branch false t187951 [(2,t187952),(8,t187953)])
theorem t160686_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,8,10,0,3,4] [] [] t160686 = true := by
  dsimp only [t160686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187951_ok,t187952_ok,t187953_ok]
  decide +kernel
def t160685 : CertTree := (.conflictDup 0 3 6 8)
theorem t160685_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,8,10,0,3,4] [] [] t160685 = true := by
  decide +kernel
def t160684 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160684_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,10,0,3,4] [12] [] t160684 = true := by
  decide +kernel
def t160683 : CertTree := (.branch false t187947 [(2,t187948),(7,t187949),(8,t187950)])
theorem t160683_ok : checkTreeNode 12 85 13 [1,5,0,9,2,10,8,0,0,3,4] [] [] t160683 = true := by
  dsimp only [t160683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187947_ok,t187948_ok,t187949_ok,t187950_ok]
  decide +kernel
def t160682 : CertTree := (.conflictDup 1 3 4 6)
theorem t160682_ok : checkTreeNode 12 85 13 [1,5,9,0,2,12,8,11,10,3,4] [] [] t160682 = true := by
  decide +kernel
def t160681 : CertTree := (.conflictDup 1 5 7 11)
theorem t160681_ok : checkTreeNode 12 85 13 [1,5,9,12,2,0,8,11,10,3,4] [] [] t160681 = true := by
  decide +kernel
def t160680 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160680_ok : checkTreeNode 12 85 13 [1,5,9,0,2,0,8,11,10,3,4] [12] [] t160680 = true := by
  decide +kernel
def t160679 : CertTree := (.conflictDup 5 7 8 11)
theorem t160679_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,8,10,12,3,4] [] [] t160679 = true := by
  decide +kernel
def t160678 : CertTree := (.conflictDup 0 5 5 8)
theorem t160678_ok : checkTreeNode 12 85 13 [1,5,9,12,2,11,8,10,0,3,4] [] [] t160678 = true := by
  decide +kernel
def t160677 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t160677_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,8,10,0,3,4] [12] [] t160677 = true := by
  decide +kernel
def t160676 : CertTree := (.branch false t187944 [(3,t187945),(8,t187946)])
theorem t160676_ok : checkTreeNode 12 85 13 [1,5,9,0,2,10,8,11,0,3,4] [] [] t160676 = true := by
  dsimp only [t160676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187944_ok,t187945_ok,t187946_ok]
  decide +kernel
def t122425 : CertTree := (.branch false t160749 [(2,t160750),(3,t160751),(5,t160752)])
theorem t122425_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,9,10,8,3,4] [] [] t122425 = true := by
  dsimp only [t122425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160749_ok,t160750_ok,t160751_ok,t160752_ok]
  decide +kernel
def t122424 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t122424_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,10,8,9,3,4] [] [] t122424 = true := by
  decide +kernel
def t122423 : CertTree := (.advance 8 10 t160748)
theorem t122423_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,10,8,9,3,4] [] [] t122423 = true := by
  dsimp only [t122423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160748_ok]
  decide +kernel
def t122422 : CertTree := (.conflictDup 1 3 8 11)
theorem t122422_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,10,8,9,3,4] [] [] t122422 = true := by
  decide +kernel
def t122421 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122421_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,10,8,9,3,4] [11] [] t122421 = true := by
  decide +kernel
def t122420 : CertTree := (.conflictDup 5 7 7 9)
theorem t122420_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,9,8,11,3,4] [] [] t122420 = true := by
  decide +kernel
def t122419 : CertTree := (.advance 4 6 t160747)
theorem t122419_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,9,8,0,3,4] [] [] t122419 = true := by
  dsimp only [t122419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160747_ok]
  decide +kernel
def t122418 : CertTree := (.conflictDup 0 3 6 8)
theorem t122418_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,9,8,0,3,4] [] [] t122418 = true := by
  decide +kernel
def t122417 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122417_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,9,8,0,3,4] [11] [] t122417 = true := by
  decide +kernel
def t122416 : CertTree := (.advance 3 5 t160746)
theorem t122416_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,9,8,11,3,4] [] [] t122416 = true := by
  dsimp only [t122416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160746_ok]
  decide +kernel
def t122415 : CertTree := (.advance 3 5 t160745)
theorem t122415_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,9,8,0,3,4] [] [] t122415 = true := by
  dsimp only [t122415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160745_ok]
  decide +kernel
def t122414 : CertTree := (.conflictDup 0 3 6 8)
theorem t122414_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,9,8,0,3,4] [] [] t122414 = true := by
  decide +kernel
def t122413 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122413_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,9,8,0,3,4] [11] [] t122413 = true := by
  decide +kernel
def t122412 : CertTree := (.branch false t160742 [(3,t160743),(5,t160744)])
theorem t122412_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,9,8,11,3,4] [] [] t122412 = true := by
  dsimp only [t122412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160742_ok,t160743_ok,t160744_ok]
  decide +kernel
def t122411 : CertTree := (.branch false t160739 [(3,t160740),(8,t160741)])
theorem t122411_ok : checkTreeNode 12 85 12 [1,5,10,0,2,11,9,8,0,3,4] [] [] t122411 = true := by
  dsimp only [t122411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160739_ok,t160740_ok,t160741_ok]
  decide +kernel
def t122410 : CertTree := (.branch false t160736 [(5,t160737),(8,t160738)])
theorem t122410_ok : checkTreeNode 12 85 12 [1,5,10,11,2,0,9,8,0,3,4] [] [] t122410 = true := by
  dsimp only [t122410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160736_ok,t160737_ok,t160738_ok]
  decide +kernel
def t122409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122409_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,9,8,0,3,4] [11] [] t122409 = true := by
  decide +kernel
def t122408 : CertTree := (.branch false t160732 [(2,t160733),(3,t160734),(6,t160735)])
theorem t122408_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,0,8,10,3,4] [] [] t122408 = true := by
  dsimp only [t122408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160732_ok,t160733_ok,t160734_ok,t160735_ok]
  decide +kernel
def t122407 : CertTree := (.branch false t160728 [(2,t160729),(3,t160730),(8,t160731)])
theorem t122407_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,10,8,0,3,4] [] [] t122407 = true := by
  dsimp only [t122407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160728_ok,t160729_ok,t160730_ok,t160731_ok]
  decide +kernel
def t122406 : CertTree := (.advance 3 5 t160727)
theorem t122406_ok : checkTreeNode 12 85 12 [1,5,0,10,2,9,0,8,0,3,4] [] [] t122406 = true := by
  dsimp only [t122406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160727_ok]
  decide +kernel
def t122405 : CertTree := (.branch false t160723 [(3,t160724),(6,t160725),(8,t160726)])
theorem t122405_ok : checkTreeNode 12 85 12 [1,5,10,0,2,9,0,8,0,3,4] [] [] t122405 = true := by
  dsimp only [t122405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160723_ok,t160724_ok,t160725_ok,t160726_ok]
  decide +kernel
def t122404 : CertTree := (.branch false t160719 [(2,t160720),(5,t160721),(6,t160722)])
theorem t122404_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,0,8,10,3,4] [] [] t122404 = true := by
  dsimp only [t122404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160719_ok,t160720_ok,t160721_ok,t160722_ok]
  decide +kernel
def t122403 : CertTree := (.branch false t160715 [(2,t160716),(5,t160717),(8,t160718)])
theorem t122403_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,10,8,0,3,4] [] [] t122403 = true := by
  dsimp only [t122403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160715_ok,t160716_ok,t160717_ok,t160718_ok]
  decide +kernel
def t122402 : CertTree := (.advance 4 6 t160714)
theorem t122402_ok : checkTreeNode 12 85 12 [1,5,0,9,2,10,0,8,0,3,4] [] [] t122402 = true := by
  dsimp only [t122402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160714_ok]
  decide +kernel
def t122401 : CertTree := (.conflictDup 6 8 8 11)
theorem t122401_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,10,8,11,3,4] [] [] t122401 = true := by
  decide +kernel
def t122400 : CertTree := (.branch false t160711 [(3,t160712),(8,t160713)])
theorem t122400_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,10,8,0,3,4] [] [] t122400 = true := by
  dsimp only [t122400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160711_ok,t160712_ok,t160713_ok]
  decide +kernel
def t122399 : CertTree := (.dual 5 [(1,p 0x2e52503c73143188)] [])
theorem t122399_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,10,8,0,3,4] [] [] t122399 = true := by
  decide +kernel
def t122398 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122398_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,10,8,0,3,4] [11] [] t122398 = true := by
  decide +kernel
def t122397 : CertTree := (.conflictDup 1 3 8 10)
theorem t122397_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,0,8,11,3,4] [] [] t122397 = true := by
  decide +kernel
def t122396 : CertTree := (.advance 4 6 t160710)
theorem t122396_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,11,8,0,3,4] [] [] t122396 = true := by
  dsimp only [t122396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160710_ok]
  decide +kernel
def t122395 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t122395_ok : checkTreeNode 12 85 12 [1,5,9,11,2,10,0,8,0,3,4] [] [] t122395 = true := by
  decide +kernel
def t122394 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122394_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,0,8,0,3,4] [11] [] t122394 = true := by
  decide +kernel
def t122393 : CertTree := (.conflictDup 5 7 7 9)
theorem t122393_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,8,10,9,3,4] [] [] t122393 = true := by
  decide +kernel
def t122392 : CertTree := (.advance 8 10 t160709)
theorem t122392_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,8,10,9,3,4] [] [] t122392 = true := by
  dsimp only [t122392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160709_ok]
  decide +kernel
def t122391 : CertTree := (.conflictDup 1 3 8 11)
theorem t122391_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,8,10,9,3,4] [] [] t122391 = true := by
  decide +kernel
def t122390 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122390_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,8,10,9,3,4] [11] [] t122390 = true := by
  decide +kernel
def t122389 : CertTree := (.conflictDup 5 7 8 11)
theorem t122389_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,9,11,3,4] [] [] t122389 = true := by
  decide +kernel
def t122388 : CertTree := (.advance 4 6 t160708)
theorem t122388_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,8,9,0,3,4] [] [] t122388 = true := by
  dsimp only [t122388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160708_ok]
  decide +kernel
def t122387 : CertTree := (.conflictDup 0 3 6 8)
theorem t122387_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,8,9,0,3,4] [] [] t122387 = true := by
  decide +kernel
def t122386 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122386_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,9,0,3,4] [11] [] t122386 = true := by
  decide +kernel
def t122385 : CertTree := (.advance 3 5 t160707)
theorem t122385_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,9,11,3,4] [] [] t122385 = true := by
  dsimp only [t122385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160707_ok]
  decide +kernel
def t122384 : CertTree := (.advance 3 5 t160706)
theorem t122384_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,8,9,0,3,4] [] [] t122384 = true := by
  dsimp only [t122384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160706_ok]
  decide +kernel
def t122383 : CertTree := (.conflictDup 0 3 6 8)
theorem t122383_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,8,9,0,3,4] [] [] t122383 = true := by
  decide +kernel
def t122382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122382_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,9,0,3,4] [11] [] t122382 = true := by
  decide +kernel
def t122381 : CertTree := (.branch false t160703 [(3,t160704),(5,t160705)])
theorem t122381_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,8,9,11,3,4] [] [] t122381 = true := by
  dsimp only [t122381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160703_ok,t160704_ok,t160705_ok]
  decide +kernel
def t122380 : CertTree := (.branch false t160700 [(3,t160701),(8,t160702)])
theorem t122380_ok : checkTreeNode 12 85 12 [1,5,10,0,2,11,8,9,0,3,4] [] [] t122380 = true := by
  dsimp only [t122380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160700_ok,t160701_ok,t160702_ok]
  decide +kernel
def t122379 : CertTree := (.branch false t160697 [(5,t160698),(8,t160699)])
theorem t122379_ok : checkTreeNode 12 85 12 [1,5,10,11,2,0,8,9,0,3,4] [] [] t122379 = true := by
  dsimp only [t122379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160697_ok,t160698_ok,t160699_ok]
  decide +kernel
def t122378 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122378_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,8,9,0,3,4] [11] [] t122378 = true := by
  decide +kernel
def t122377 : CertTree := (.branch false t160693 [(2,t160694),(3,t160695),(8,t160696)])
theorem t122377_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,8,10,0,3,4] [] [] t122377 = true := by
  dsimp only [t122377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160693_ok,t160694_ok,t160695_ok,t160696_ok]
  decide +kernel
def t122376 : CertTree := (.advance 3 5 t160692)
theorem t122376_ok : checkTreeNode 12 85 12 [1,5,0,10,2,9,8,0,0,3,4] [] [] t122376 = true := by
  dsimp only [t122376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160692_ok]
  decide +kernel
def t122375 : CertTree := (.branch false t160688 [(2,t160689),(5,t160690),(7,t160691)])
theorem t122375_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,8,0,10,3,4] [] [] t122375 = true := by
  dsimp only [t122375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160688_ok,t160689_ok,t160690_ok,t160691_ok]
  decide +kernel
def t122374 : CertTree := (.branch false t160684 [(2,t160685),(5,t160686),(8,t160687)])
theorem t122374_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,8,10,0,3,4] [] [] t122374 = true := by
  dsimp only [t122374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160684_ok,t160685_ok,t160686_ok,t160687_ok]
  decide +kernel
def t122373 : CertTree := (.advance 4 6 t160683)
theorem t122373_ok : checkTreeNode 12 85 12 [1,5,0,9,2,10,8,0,0,3,4] [] [] t122373 = true := by
  dsimp only [t122373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160683_ok]
  decide +kernel
def t122372 : CertTree := (.branch false t160680 [(3,t160681),(5,t160682)])
theorem t122372_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,11,10,3,4] [] [] t122372 = true := by
  dsimp only [t122372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160680_ok,t160681_ok,t160682_ok]
  decide +kernel
def t122371 : CertTree := (.conflictDup 4 6 8 10)
theorem t122371_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,8,0,10,3,4] [] [] t122371 = true := by
  decide +kernel
def t122370 : CertTree := (.conflictDup 3 5 8 10)
theorem t122370_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,8,0,10,3,4] [] [] t122370 = true := by
  decide +kernel
def t122369 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122369_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,0,10,3,4] [11] [] t122369 = true := by
  decide +kernel
def t122368 : CertTree := (.conflictDup 6 8 8 11)
theorem t122368_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,10,11,3,4] [] [] t122368 = true := by
  decide +kernel
def t122367 : CertTree := (.branch false t160677 [(3,t160678),(8,t160679)])
theorem t122367_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,8,10,0,3,4] [] [] t122367 = true := by
  dsimp only [t122367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160677_ok,t160678_ok,t160679_ok]
  decide +kernel
def t122366 : CertTree := (.dual 5 [(1,p 0x2e52503c73143188)] [])
theorem t122366_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,8,10,0,3,4] [] [] t122366 = true := by
  decide +kernel
def t122365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122365_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,10,0,3,4] [11] [] t122365 = true := by
  decide +kernel
def t122364 : CertTree := (.conflictDup 5 7 8 11)
theorem t122364_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,0,11,3,4] [] [] t122364 = true := by
  decide +kernel
def t122363 : CertTree := (.advance 4 6 t160676)
theorem t122363_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,11,0,3,4] [] [] t122363 = true := by
  dsimp only [t122363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160676_ok]
  decide +kernel
def t122362 : CertTree := (.conflictDup 2 4 4 7)
theorem t122362_ok : checkTreeNode 12 85 12 [1,5,9,11,2,10,8,0,0,3,4] [] [] t122362 = true := by
  decide +kernel
def t122361 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t122361_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,0,0,3,4] [11] [] t122361 = true := by
  decide +kernel
def t85434 : CertTree := (.advance 8 10 t122425)
theorem t85434_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,10,8,3,4] [] [] t85434 = true := by
  dsimp only [t85434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122425_ok]
  decide +kernel
def t85433 : CertTree := (.dual 8 [(1,p 0xa90838b1c318818c2),(1,p 0x890838b1c318818c2),(2,p 0x21081618c6)] [])
theorem t85433_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,9,0,8,3,4] [] [] t85433 = true := by
  decide +kernel
def t85432 : CertTree := (.dual 9999 [(769,p 0x2e520e3c731431882c518828c2),(3077,p 0x421034631418c6),(1539,p 0x4210)] [])
theorem t85432_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,9,0,8,3,4] [] [] t85432 = true := by
  decide +kernel
def t85431 : CertTree := (.conflictDup 1 3 8 11)
theorem t85431_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,9,0,8,3,4] [] [] t85431 = true := by
  decide +kernel
def t85430 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85430_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,0,8,3,4] [10] [] t85430 = true := by
  decide +kernel
def t85429 : CertTree := (.branch false t122421 [(2,t122422),(3,t122423),(5,t122424)])
theorem t85429_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,10,8,9,3,4] [] [] t85429 = true := by
  dsimp only [t85429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122421_ok,t122422_ok,t122423_ok,t122424_ok]
  decide +kernel
def t85428 : CertTree := (.conflictDup 4 6 8 10)
theorem t85428_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,0,8,9,3,4] [] [] t85428 = true := by
  decide +kernel
def t85427 : CertTree := (.conflictDup 3 5 8 10)
theorem t85427_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,0,8,9,3,4] [] [] t85427 = true := by
  decide +kernel
def t85426 : CertTree := (.conflictDup 0 3 8 11)
theorem t85426_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,0,8,9,3,4] [] [] t85426 = true := by
  decide +kernel
def t85425 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t85425_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,0,8,9,3,4] [10] [] t85425 = true := by
  decide +kernel
def t85424 : CertTree := (.conflictDup 6 8 8 11)
theorem t85424_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,8,10,3,4] [] [] t85424 = true := by
  decide +kernel
def t85423 : CertTree := (.branch false t122417 [(2,t122418),(3,t122419),(8,t122420)])
theorem t85423_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,9,8,0,3,4] [] [] t85423 = true := by
  dsimp only [t85423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122417_ok,t122418_ok,t122419_ok,t122420_ok]
  decide +kernel
def t85422 : CertTree := (.branch false t122413 [(2,t122414),(5,t122415),(8,t122416)])
theorem t85422_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,9,8,0,3,4] [] [] t85422 = true := by
  dsimp only [t85422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122413_ok,t122414_ok,t122415_ok,t122416_ok]
  decide +kernel
def t85421 : CertTree := (.branch false t122409 [(3,t122410),(5,t122411),(8,t122412)])
theorem t85421_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,9,8,0,3,4] [] [] t85421 = true := by
  dsimp only [t85421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122409_ok,t122410_ok,t122411_ok,t122412_ok]
  decide +kernel
def t85420 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85420_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,8,0,3,4] [10] [] t85420 = true := by
  decide +kernel
def t85419 : CertTree := (.advance 4 6 t122408)
theorem t85419_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,0,8,10,3,4] [] [] t85419 = true := by
  dsimp only [t85419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122408_ok]
  decide +kernel
def t85418 : CertTree := (.advance 4 6 t122407)
theorem t85418_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,10,8,0,3,4] [] [] t85418 = true := by
  dsimp only [t85418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122407_ok]
  decide +kernel
def t85417 : CertTree := (.advance 4 6 t122406)
theorem t85417_ok : checkTreeNode 12 85 11 [1,5,0,10,2,9,0,8,0,3,4] [] [] t85417 = true := by
  dsimp only [t85417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122406_ok]
  decide +kernel
def t85416 : CertTree := (.advance 4 6 t122405)
theorem t85416_ok : checkTreeNode 12 85 11 [1,5,10,0,2,9,0,8,0,3,4] [] [] t85416 = true := by
  dsimp only [t85416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122405_ok]
  decide +kernel
def t85415 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85415_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,0,8,0,3,4] [10] [] t85415 = true := by
  decide +kernel
def t85414 : CertTree := (.advance 3 5 t122404)
theorem t85414_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,0,8,10,3,4] [] [] t85414 = true := by
  dsimp only [t85414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122404_ok]
  decide +kernel
def t85413 : CertTree := (.advance 3 5 t122403)
theorem t85413_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,10,8,0,3,4] [] [] t85413 = true := by
  dsimp only [t85413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122403_ok]
  decide +kernel
def t85412 : CertTree := (.advance 3 5 t122402)
theorem t85412_ok : checkTreeNode 12 85 11 [1,5,0,9,2,10,0,8,0,3,4] [] [] t85412 = true := by
  dsimp only [t85412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122402_ok]
  decide +kernel
def t85411 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85411_ok : checkTreeNode 12 85 11 [1,5,10,9,2,0,0,8,0,3,4] [] [] t85411 = true := by
  decide +kernel
def t85410 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85410_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,0,8,0,3,4] [10] [] t85410 = true := by
  decide +kernel
def t85409 : CertTree := (.dual 2 [(1,p 0xf3463142908)] [])
theorem t85409_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,0,8,10,3,4] [] [] t85409 = true := by
  decide +kernel
def t85408 : CertTree := (.branch false t122398 [(3,t122399),(5,t122400),(8,t122401)])
theorem t85408_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,10,8,0,3,4] [] [] t85408 = true := by
  dsimp only [t85408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122398_ok,t122399_ok,t122400_ok,t122401_ok]
  decide +kernel
def t85407 : CertTree := (.branch false t122394 [(3,t122395),(6,t122396),(8,t122397)])
theorem t85407_ok : checkTreeNode 12 85 11 [1,5,9,0,2,10,0,8,0,3,4] [] [] t85407 = true := by
  dsimp only [t85407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122394_ok,t122395_ok,t122396_ok,t122397_ok]
  decide +kernel
def t85406 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85406_ok : checkTreeNode 12 85 11 [1,5,9,10,2,0,0,8,0,3,4] [] [] t85406 = true := by
  decide +kernel
def t85405 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85405_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,0,8,0,3,4] [10] [] t85405 = true := by
  decide +kernel
def t85404 : CertTree := (.branch false t122390 [(2,t122391),(3,t122392),(5,t122393)])
theorem t85404_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,10,9,3,4] [] [] t85404 = true := by
  dsimp only [t85404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122390_ok,t122391_ok,t122392_ok,t122393_ok]
  decide +kernel
def t85403 : CertTree := (.conflictDup 4 6 8 10)
theorem t85403_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,8,0,9,3,4] [] [] t85403 = true := by
  decide +kernel
def t85402 : CertTree := (.conflictDup 3 5 8 10)
theorem t85402_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,8,0,9,3,4] [] [] t85402 = true := by
  decide +kernel
def t85401 : CertTree := (.conflictDup 0 3 8 11)
theorem t85401_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,8,0,9,3,4] [] [] t85401 = true := by
  decide +kernel
def t85400 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85400_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,0,9,3,4] [10] [] t85400 = true := by
  decide +kernel
def t85399 : CertTree := (.conflictDup 6 8 8 11)
theorem t85399_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,9,10,3,4] [] [] t85399 = true := by
  decide +kernel
def t85398 : CertTree := (.branch false t122386 [(2,t122387),(3,t122388),(8,t122389)])
theorem t85398_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,8,9,0,3,4] [] [] t85398 = true := by
  dsimp only [t85398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122386_ok,t122387_ok,t122388_ok,t122389_ok]
  decide +kernel
def t85397 : CertTree := (.branch false t122382 [(2,t122383),(5,t122384),(8,t122385)])
theorem t85397_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,8,9,0,3,4] [] [] t85397 = true := by
  dsimp only [t85397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122382_ok,t122383_ok,t122384_ok,t122385_ok]
  decide +kernel
def t85396 : CertTree := (.branch false t122378 [(3,t122379),(5,t122380),(8,t122381)])
theorem t85396_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,8,9,0,3,4] [] [] t85396 = true := by
  dsimp only [t85396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122378_ok,t122379_ok,t122380_ok,t122381_ok]
  decide +kernel
def t85395 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85395_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,9,0,3,4] [10] [] t85395 = true := by
  decide +kernel
def t85394 : CertTree := (.conflictDup 5 7 8 11)
theorem t85394_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,0,10,3,4] [] [] t85394 = true := by
  decide +kernel
def t85393 : CertTree := (.advance 4 6 t122377)
theorem t85393_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,10,0,3,4] [] [] t85393 = true := by
  dsimp only [t85393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122377_ok]
  decide +kernel
def t85392 : CertTree := (.advance 4 6 t122376)
theorem t85392_ok : checkTreeNode 12 85 11 [1,5,0,10,2,9,8,0,0,3,4] [] [] t85392 = true := by
  dsimp only [t85392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122376_ok]
  decide +kernel
def t85391 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t85391_ok : checkTreeNode 12 85 11 [1,5,10,0,2,9,8,0,0,3,4] [] [] t85391 = true := by
  decide +kernel
def t85390 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t85390_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,0,0,3,4] [10] [] t85390 = true := by
  decide +kernel
def t85389 : CertTree := (.advance 3 5 t122375)
theorem t85389_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,0,10,3,4] [] [] t85389 = true := by
  dsimp only [t85389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122375_ok]
  decide +kernel
def t85388 : CertTree := (.advance 3 5 t122374)
theorem t85388_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,10,0,3,4] [] [] t85388 = true := by
  dsimp only [t85388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122374_ok]
  decide +kernel
def t85387 : CertTree := (.advance 3 5 t122373)
theorem t85387_ok : checkTreeNode 12 85 11 [1,5,0,9,2,10,8,0,0,3,4] [] [] t85387 = true := by
  dsimp only [t85387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122373_ok]
  decide +kernel
def t85386 : CertTree := (.dual 9998 [(256,p 0x175ca41c89062873103186),(257,p 0xbae4a0e4473143988),(513,p 0xbae4a0e4473143188),(256,p 0xbaa4a0e4473143188),(256,p 0xba6420e3c73143188)] [])
theorem t85386_ok : checkTreeNode 12 85 11 [1,5,10,9,2,0,8,0,0,3,4] [] [] t85386 = true := by
  decide +kernel
def t85385 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85385_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,0,0,3,4] [10] [] t85385 = true := by
  decide +kernel
def t85384 : CertTree := (.branch false t122369 [(3,t122370),(5,t122371),(7,t122372)])
theorem t85384_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,0,10,3,4] [] [] t85384 = true := by
  dsimp only [t85384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122369_ok,t122370_ok,t122371_ok,t122372_ok]
  decide +kernel
def t85383 : CertTree := (.branch false t122365 [(3,t122366),(5,t122367),(8,t122368)])
theorem t85383_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,10,0,3,4] [] [] t85383 = true := by
  dsimp only [t85383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122365_ok,t122366_ok,t122367_ok,t122368_ok]
  decide +kernel
def t85382 : CertTree := (.branch false t122361 [(3,t122362),(7,t122363),(8,t122364)])
theorem t85382_ok : checkTreeNode 12 85 11 [1,5,9,0,2,10,8,0,0,3,4] [] [] t85382 = true := by
  dsimp only [t85382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122361_ok,t122362_ok,t122363_ok,t122364_ok]
  decide +kernel
def t85381 : CertTree := (.dual 9998 [(256,p 0x175ca41c89062873103186),(257,p 0xbae4a0e4473143988),(513,p 0xbae4a0e4473143188),(256,p 0xbaa4a0e4473143188),(256,p 0xba6420e3c73143188)] [])
theorem t85381_ok : checkTreeNode 12 85 11 [1,5,9,10,2,0,8,0,0,3,4] [] [] t85381 = true := by
  decide +kernel
def t85380 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85380_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,0,0,3,4] [10] [] t85380 = true := by
  decide +kernel
def t49458 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t49458_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,9,8,3,4] [] [] t49458 = true := by
  decide +kernel
def t49457 : CertTree := (.branch false t85430 [(2,t85431),(3,t85432),(5,t85433),(7,t85434)])
theorem t49457_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,9,0,8,3,4] [] [] t49457 = true := by
  dsimp only [t49457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85430_ok,t85431_ok,t85432_ok,t85433_ok,t85434_ok]
  decide +kernel
def t49456 : CertTree := (.conflictDup 4 6 8 10)
theorem t49456_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,0,0,8,3,4] [] [] t49456 = true := by
  decide +kernel
def t49455 : CertTree := (.conflictDup 3 5 8 10)
theorem t49455_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,0,0,8,3,4] [] [] t49455 = true := by
  decide +kernel
def t49454 : CertTree := (.conflictDup 0 3 8 11)
theorem t49454_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,0,0,8,3,4] [] [] t49454 = true := by
  decide +kernel
def t49453 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t49453_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,0,8,3,4] [9] [] t49453 = true := by
  decide +kernel
def t49452 : CertTree := (.branch false t85425 [(2,t85426),(3,t85427),(5,t85428),(6,t85429)])
theorem t49452_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,8,9,3,4] [] [] t49452 = true := by
  dsimp only [t49452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85425_ok,t85426_ok,t85427_ok,t85428_ok,t85429_ok]
  decide +kernel
def t49451 : CertTree := (.branch false t85420 [(2,t85421),(3,t85422),(5,t85423),(8,t85424)])
theorem t49451_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,9,8,0,3,4] [] [] t49451 = true := by
  dsimp only [t49451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85420_ok,t85421_ok,t85422_ok,t85423_ok,t85424_ok]
  decide +kernel
def t49450 : CertTree := (.branch false t85415 [(2,t85416),(3,t85417),(6,t85418),(8,t85419)])
theorem t49450_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,0,8,0,3,4] [] [] t49450 = true := by
  dsimp only [t49450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85415_ok,t85416_ok,t85417_ok,t85418_ok,t85419_ok]
  decide +kernel
def t49449 : CertTree := (.branch false t85410 [(2,t85411),(5,t85412),(6,t85413),(8,t85414)])
theorem t49449_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,0,8,0,3,4] [] [] t49449 = true := by
  dsimp only [t49449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85410_ok,t85411_ok,t85412_ok,t85413_ok,t85414_ok]
  decide +kernel
def t49448 : CertTree := (.branch false t85405 [(3,t85406),(5,t85407),(6,t85408),(8,t85409)])
theorem t49448_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,0,8,0,3,4] [] [] t49448 = true := by
  dsimp only [t49448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85405_ok,t85406_ok,t85407_ok,t85408_ok,t85409_ok]
  decide +kernel
def t49447 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49447_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,8,0,3,4] [9] [] t49447 = true := by
  decide +kernel
def t49446 : CertTree := (.branch false t85400 [(2,t85401),(3,t85402),(5,t85403),(7,t85404)])
theorem t49446_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,9,3,4] [] [] t49446 = true := by
  dsimp only [t49446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85400_ok,t85401_ok,t85402_ok,t85403_ok,t85404_ok]
  decide +kernel
def t49445 : CertTree := (.branch false t85395 [(2,t85396),(3,t85397),(5,t85398),(8,t85399)])
theorem t49445_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,9,0,3,4] [] [] t49445 = true := by
  dsimp only [t49445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85395_ok,t85396_ok,t85397_ok,t85398_ok,t85399_ok]
  decide +kernel
def t49444 : CertTree := (.branch false t85390 [(2,t85391),(3,t85392),(7,t85393),(8,t85394)])
theorem t49444_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,8,0,0,3,4] [] [] t49444 = true := by
  dsimp only [t49444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85390_ok,t85391_ok,t85392_ok,t85393_ok,t85394_ok]
  decide +kernel
def t49443 : CertTree := (.branch false t85385 [(2,t85386),(5,t85387),(7,t85388),(8,t85389)])
theorem t49443_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,8,0,0,3,4] [] [] t49443 = true := by
  dsimp only [t49443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85385_ok,t85386_ok,t85387_ok,t85388_ok,t85389_ok]
  decide +kernel
def t49442 : CertTree := (.branch false t85380 [(3,t85381),(5,t85382),(7,t85383),(8,t85384)])
theorem t49442_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,8,0,0,3,4] [] [] t49442 = true := by
  dsimp only [t49442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85380_ok,t85381_ok,t85382_ok,t85383_ok,t85384_ok]
  decide +kernel
def t49441 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49441_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,0,3,4] [9] [] t49441 = true := by
  decide +kernel
def t25996 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25996_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,0,4,3] [8] [] t25996 = true := by
  decide +kernel
def t25552 : CertTree := (.branch false t49453 [(2,t49454),(3,t49455),(5,t49456),(6,t49457),(7,t49458)])
theorem t25552_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,8,3,4] [] [] t25552 = true := by
  dsimp only [t25552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49453_ok,t49454_ok,t49455_ok,t49456_ok,t49457_ok,t49458_ok]
  decide +kernel
def t25551 : CertTree := (.branch false t49447 [(2,t49448),(3,t49449),(5,t49450),(6,t49451),(8,t49452)])
theorem t25551_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,8,0,3,4] [] [] t25551 = true := by
  dsimp only [t25551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49447_ok,t49448_ok,t49449_ok,t49450_ok,t49451_ok,t49452_ok]
  decide +kernel
def t25550 : CertTree := (.branch false t49441 [(2,t49442),(3,t49443),(5,t49444),(7,t49445),(8,t49446)])
theorem t25550_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,0,0,3,4] [] [] t25550 = true := by
  dsimp only [t25550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49441_ok,t49442_ok,t49443_ok,t49444_ok,t49445_ok,t49446_ok]
  decide +kernel
end Pure12L85
