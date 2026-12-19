import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t193348 : CertTree := (.conflictDup 6 8 8 11)
theorem t193348_ok : checkTreeNode 12 85 14 [1,3,0,9,8,7,13,5,6,10,2] [] [] t193348 = true := by
  decide +kernel
def t193347 : CertTree := (.conflictDup 1 3 8 10)
theorem t193347_ok : checkTreeNode 12 85 14 [1,3,13,9,8,7,0,5,6,10,2] [] [] t193347 = true := by
  decide +kernel
def t193346 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193346_ok : checkTreeNode 12 85 14 [1,3,0,9,8,7,0,5,6,10,2] [13] [] t193346 = true := by
  decide +kernel
def t193345 : CertTree := (.conflictDup 4 6 6 9)
theorem t193345_ok : checkTreeNode 12 85 14 [1,3,0,8,7,13,9,5,6,10,2] [] [] t193345 = true := by
  decide +kernel
def t193344 : CertTree := (.conflictDup 1 3 8 10)
theorem t193344_ok : checkTreeNode 12 85 14 [1,3,13,8,7,0,9,5,6,10,2] [] [] t193344 = true := by
  decide +kernel
def t193343 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193343_ok : checkTreeNode 12 85 14 [1,3,0,8,7,0,9,5,6,10,2] [13] [] t193343 = true := by
  decide +kernel
def t193342 : CertTree := (.conflictDup 4 6 7 10)
theorem t193342_ok : checkTreeNode 12 85 14 [1,3,0,7,8,13,9,5,6,10,2] [] [] t193342 = true := by
  decide +kernel
def t193341 : CertTree := (.conflictDup 1 3 8 10)
theorem t193341_ok : checkTreeNode 12 85 14 [1,3,13,7,8,0,9,5,6,10,2] [] [] t193341 = true := by
  decide +kernel
def t193340 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193340_ok : checkTreeNode 12 85 14 [1,3,0,7,8,0,9,5,6,10,2] [13] [] t193340 = true := by
  decide +kernel
def t193339 : CertTree := (.conflictDup 6 8 8 11)
theorem t193339_ok : checkTreeNode 12 85 14 [1,3,0,7,8,9,13,5,6,10,2] [] [] t193339 = true := by
  decide +kernel
def t193338 : CertTree := (.conflictDup 1 3 8 10)
theorem t193338_ok : checkTreeNode 12 85 14 [1,3,13,7,8,9,0,5,6,10,2] [] [] t193338 = true := by
  decide +kernel
def t193337 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193337_ok : checkTreeNode 12 85 14 [1,3,0,7,8,9,0,5,6,10,2] [13] [] t193337 = true := by
  decide +kernel
def t170330 : CertTree := (.branch false t193346 [(2,t193347),(6,t193348)])
theorem t170330_ok : checkTreeNode 12 85 13 [1,3,0,9,8,7,0,5,6,10,2] [] [] t170330 = true := by
  dsimp only [t170330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193346_ok,t193347_ok,t193348_ok]
  decide +kernel
def t170329 : CertTree := (.branch false t193343 [(2,t193344),(5,t193345)])
theorem t170329_ok : checkTreeNode 12 85 13 [1,3,0,8,7,0,9,5,6,10,2] [] [] t170329 = true := by
  dsimp only [t170329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193343_ok,t193344_ok,t193345_ok]
  decide +kernel
def t170328 : CertTree := (.branch false t193340 [(2,t193341),(5,t193342)])
theorem t170328_ok : checkTreeNode 12 85 13 [1,3,0,7,8,0,9,5,6,10,2] [] [] t170328 = true := by
  dsimp only [t170328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193340_ok,t193341_ok,t193342_ok]
  decide +kernel
def t170327 : CertTree := (.branch false t193337 [(2,t193338),(6,t193339)])
theorem t170327_ok : checkTreeNode 12 85 13 [1,3,0,7,8,9,0,5,6,10,2] [] [] t170327 = true := by
  dsimp only [t170327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193337_ok,t193338_ok,t193339_ok]
  decide +kernel
def t135212 : CertTree := (.advance 9 11 t170330)
theorem t135212_ok : checkTreeNode 12 85 12 [1,3,0,9,8,7,0,5,6,10,2] [] [] t135212 = true := by
  dsimp only [t135212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170330_ok]
  decide +kernel
def t135211 : CertTree := (.advance 9 11 t170329)
theorem t135211_ok : checkTreeNode 12 85 12 [1,3,0,8,7,0,9,5,6,10,2] [] [] t135211 = true := by
  dsimp only [t135211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170329_ok]
  decide +kernel
def t135210 : CertTree := (.advance 9 11 t170328)
theorem t135210_ok : checkTreeNode 12 85 12 [1,3,0,7,8,0,9,5,6,10,2] [] [] t135210 = true := by
  dsimp only [t135210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170328_ok]
  decide +kernel
def t135209 : CertTree := (.advance 9 11 t170327)
theorem t135209_ok : checkTreeNode 12 85 12 [1,3,0,7,8,9,0,5,6,10,2] [] [] t135209 = true := by
  dsimp only [t135209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170327_ok]
  decide +kernel
def t97002 : CertTree := (.advance 7 9 t135212)
theorem t97002_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,5,6,10,2] [] [] t97002 = true := by
  dsimp only [t97002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135212_ok]
  decide +kernel
def t97001 : CertTree := (.conflictDup 4 6 6 8)
theorem t97001_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,10,5,6,0,2] [] [] t97001 = true := by
  decide +kernel
def t97000 : CertTree := (.dual 10002 [(233,p 0x5cb5245a9054939841ca),(930,p 0x5cb5245a904c839839ca),(465,p 0x2e5a922d482641cc)] [])
theorem t97000_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,0,5,6,0,2] [] [] t97000 = true := by
  decide +kernel
def t96999 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96999_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,5,6,0,2] [10] [] t96999 = true := by
  decide +kernel
def t96998 : CertTree := (.conflictDup 1 3 9 11)
theorem t96998_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,5,6,10,2] [] [] t96998 = true := by
  decide +kernel
def t96997 : CertTree := (.conflictDup 4 6 6 8)
theorem t96997_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,10,5,6,0,2] [] [] t96997 = true := by
  decide +kernel
def t96996 : CertTree := (.dual 10002 [(233,p 0x5cb5245a9054939841ca),(930,p 0x5cb5245a904c839839ca),(465,p 0x2e5a922d482641cc)] [])
theorem t96996_ok : checkTreeNode 12 85 11 [1,3,9,10,8,7,0,5,6,0,2] [] [] t96996 = true := by
  decide +kernel
def t96995 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t96995_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,5,6,0,2] [10] [] t96995 = true := by
  decide +kernel
def t96994 : CertTree := (.conflictDup 4 6 8 10)
theorem t96994_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,5,6,10,2] [] [] t96994 = true := by
  decide +kernel
def t96993 : CertTree := (.conflictDup 3 5 5 7)
theorem t96993_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,10,5,6,0,2] [] [] t96993 = true := by
  decide +kernel
def t96992 : CertTree := (.dual 10002 [(233,p 0x5cb5245a9054939841ca),(930,p 0x5cb5245a904c839839ca),(465,p 0x2e5a922d482641cc)] [])
theorem t96992_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,0,5,6,0,2] [] [] t96992 = true := by
  decide +kernel
def t96991 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96991_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,5,6,0,2] [10] [] t96991 = true := by
  decide +kernel
def t96990 : CertTree := (.conflictDup 3 5 8 10)
theorem t96990_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,5,6,10,2] [] [] t96990 = true := by
  decide +kernel
def t96989 : CertTree := (.conflictDup 4 6 6 8)
theorem t96989_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,10,5,6,0,2] [] [] t96989 = true := by
  decide +kernel
def t96988 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96988_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,0,5,6,0,2] [] [] t96988 = true := by
  decide +kernel
def t96987 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96987_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,5,6,0,2] [10] [] t96987 = true := by
  decide +kernel
def t96986 : CertTree := (.conflictDup 1 3 9 11)
theorem t96986_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,5,6,10,2] [] [] t96986 = true := by
  decide +kernel
def t96985 : CertTree := (.conflictDup 4 6 6 8)
theorem t96985_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,10,5,6,0,2] [] [] t96985 = true := by
  decide +kernel
def t96984 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96984_ok : checkTreeNode 12 85 11 [1,3,9,10,7,8,0,5,6,0,2] [] [] t96984 = true := by
  decide +kernel
def t96983 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t96983_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,5,6,0,2] [10] [] t96983 = true := by
  decide +kernel
def t96982 : CertTree := (.advance 7 9 t135211)
theorem t96982_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,9,5,6,10,2] [] [] t96982 = true := by
  dsimp only [t96982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135211_ok]
  decide +kernel
def t96981 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96981_ok : checkTreeNode 12 85 11 [1,3,0,8,7,10,9,5,6,0,2] [] [] t96981 = true := by
  decide +kernel
def t96980 : CertTree := (.conflictDup 0 3 6 8)
theorem t96980_ok : checkTreeNode 12 85 11 [1,3,10,8,7,0,9,5,6,0,2] [] [] t96980 = true := by
  decide +kernel
def t96979 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t96979_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,9,5,6,0,2] [10] [] t96979 = true := by
  decide +kernel
def t96978 : CertTree := (.conflictDup 4 6 8 10)
theorem t96978_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,5,6,10,2] [] [] t96978 = true := by
  decide +kernel
def t96977 : CertTree := (.conflictDup 3 5 6 8)
theorem t96977_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,10,5,6,0,2] [] [] t96977 = true := by
  decide +kernel
def t96976 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96976_ok : checkTreeNode 12 85 11 [1,3,10,8,7,9,0,5,6,0,2] [] [] t96976 = true := by
  decide +kernel
def t96975 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96975_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,5,6,0,2] [10] [] t96975 = true := by
  decide +kernel
def t96974 : CertTree := (.conflictDup 3 5 8 10)
theorem t96974_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,5,6,10,2] [] [] t96974 = true := by
  decide +kernel
def t96973 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96973_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,10,5,6,0,2] [] [] t96973 = true := by
  decide +kernel
def t96972 : CertTree := (.conflictDup 2 4 4 6)
theorem t96972_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,0,5,6,0,2] [] [] t96972 = true := by
  decide +kernel
def t96971 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96971_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,5,6,0,2] [10] [] t96971 = true := by
  decide +kernel
def t96970 : CertTree := (.advance 7 9 t135210)
theorem t96970_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,9,5,6,10,2] [] [] t96970 = true := by
  dsimp only [t96970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135210_ok]
  decide +kernel
def t96969 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96969_ok : checkTreeNode 12 85 11 [1,3,0,7,8,10,9,5,6,0,2] [] [] t96969 = true := by
  decide +kernel
def t96968 : CertTree := (.conflictDup 1 4 6 9)
theorem t96968_ok : checkTreeNode 12 85 11 [1,3,10,7,8,0,9,5,6,0,2] [] [] t96968 = true := by
  decide +kernel
def t96967 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t96967_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,9,5,6,0,2] [10] [] t96967 = true := by
  decide +kernel
def t96966 : CertTree := (.advance 7 9 t135209)
theorem t96966_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,5,6,10,2] [] [] t96966 = true := by
  dsimp only [t96966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135209_ok]
  decide +kernel
def t96965 : CertTree := (.conflictDup 3 5 6 8)
theorem t96965_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,10,5,6,0,2] [] [] t96965 = true := by
  decide +kernel
def t96964 : CertTree := (.conflictDup 2 4 4 6)
theorem t96964_ok : checkTreeNode 12 85 11 [1,3,10,7,8,9,0,5,6,0,2] [] [] t96964 = true := by
  decide +kernel
def t96963 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96963_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,5,6,0,2] [10] [] t96963 = true := by
  decide +kernel
def t59480 : CertTree := (.conflictDup 7 9 9 11)
theorem t59480_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,5,6,9,2] [] [] t59480 = true := by
  decide +kernel
def t59479 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t59479_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,9,5,6,0,2] [] [] t59479 = true := by
  decide +kernel
def t59478 : CertTree := (.branch false t96999 [(2,t97000),(6,t97001),(9,t97002)])
theorem t59478_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,0,5,6,0,2] [] [] t59478 = true := by
  dsimp only [t59478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96999_ok,t97000_ok,t97001_ok,t97002_ok]
  decide +kernel
def t59477 : CertTree := (.branch false t96995 [(3,t96996),(6,t96997),(9,t96998)])
theorem t59477_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,0,5,6,0,2] [] [] t59477 = true := by
  dsimp only [t59477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96995_ok,t96996_ok,t96997_ok,t96998_ok]
  decide +kernel
def t59476 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59476_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,5,6,0,2] [9] [] t59476 = true := by
  decide +kernel
def t59475 : CertTree := (.conflictDup 7 9 9 11)
theorem t59475_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,5,6,9,2] [] [] t59475 = true := by
  decide +kernel
def t59474 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59474_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,9,5,6,0,2] [] [] t59474 = true := by
  decide +kernel
def t59473 : CertTree := (.branch false t96991 [(2,t96992),(6,t96993),(9,t96994)])
theorem t59473_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,0,5,6,0,2] [] [] t59473 = true := by
  dsimp only [t59473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96991_ok,t96992_ok,t96993_ok,t96994_ok]
  decide +kernel
def t59472 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59472_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,0,5,6,0,2] [] [] t59472 = true := by
  decide +kernel
def t59471 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59471_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,5,6,0,2] [9] [] t59471 = true := by
  decide +kernel
def t59470 : CertTree := (.conflictDup 7 9 9 11)
theorem t59470_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,5,6,9,2] [] [] t59470 = true := by
  decide +kernel
def t59469 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t59469_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,9,5,6,0,2] [] [] t59469 = true := by
  decide +kernel
def t59468 : CertTree := (.branch false t96987 [(2,t96988),(6,t96989),(9,t96990)])
theorem t59468_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,0,5,6,0,2] [] [] t59468 = true := by
  dsimp only [t59468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96987_ok,t96988_ok,t96989_ok,t96990_ok]
  decide +kernel
def t59467 : CertTree := (.branch false t96983 [(3,t96984),(6,t96985),(9,t96986)])
theorem t59467_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,0,5,6,0,2] [] [] t59467 = true := by
  dsimp only [t59467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96983_ok,t96984_ok,t96985_ok,t96986_ok]
  decide +kernel
def t59466 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59466_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,5,6,0,2] [9] [] t59466 = true := by
  decide +kernel
def t59465 : CertTree := (.conflictDup 7 9 9 11)
theorem t59465_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,5,6,9,2] [] [] t59465 = true := by
  decide +kernel
def t59464 : CertTree := (.branch false t96979 [(2,t96980),(5,t96981),(9,t96982)])
theorem t59464_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,9,5,6,0,2] [] [] t59464 = true := by
  dsimp only [t59464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96979_ok,t96980_ok,t96981_ok,t96982_ok]
  decide +kernel
def t59463 : CertTree := (.branch false t96975 [(2,t96976),(6,t96977),(9,t96978)])
theorem t59463_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,0,5,6,0,2] [] [] t59463 = true := by
  dsimp only [t59463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96975_ok,t96976_ok,t96977_ok,t96978_ok]
  decide +kernel
def t59462 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59462_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,0,5,6,0,2] [] [] t59462 = true := by
  decide +kernel
def t59461 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59461_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,5,6,0,2] [9] [] t59461 = true := by
  decide +kernel
def t59460 : CertTree := (.conflictDup 6 8 8 10)
theorem t59460_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,9,5,6,8,2] [] [] t59460 = true := by
  decide +kernel
def t59459 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t59459_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,0,5,6,8,2] [] [] t59459 = true := by
  decide +kernel
def t59458 : CertTree := (.conflictDup 3 5 8 11)
theorem t59458_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,0,5,6,8,2] [] [] t59458 = true := by
  decide +kernel
def t59457 : CertTree := (.conflictDup 2 4 8 11)
theorem t59457_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,0,5,6,8,2] [] [] t59457 = true := by
  decide +kernel
def t59456 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59456_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,5,6,8,2] [9] [] t59456 = true := by
  decide +kernel
def t59455 : CertTree := (.conflictDup 7 9 9 11)
theorem t59455_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,5,6,9,2] [] [] t59455 = true := by
  decide +kernel
def t59454 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59454_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,9,5,6,0,2] [] [] t59454 = true := by
  decide +kernel
def t59453 : CertTree := (.branch false t96971 [(2,t96972),(6,t96973),(9,t96974)])
theorem t59453_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,0,5,6,0,2] [] [] t59453 = true := by
  dsimp only [t59453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96971_ok,t96972_ok,t96973_ok,t96974_ok]
  decide +kernel
def t59452 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59452_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,0,5,6,0,2] [] [] t59452 = true := by
  decide +kernel
def t59451 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59451_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,5,6,0,2] [9] [] t59451 = true := by
  decide +kernel
def t59450 : CertTree := (.conflictDup 7 9 9 11)
theorem t59450_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,5,6,9,2] [] [] t59450 = true := by
  decide +kernel
def t59449 : CertTree := (.branch false t96967 [(2,t96968),(5,t96969),(9,t96970)])
theorem t59449_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,9,5,6,0,2] [] [] t59449 = true := by
  dsimp only [t59449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96967_ok,t96968_ok,t96969_ok,t96970_ok]
  decide +kernel
def t59448 : CertTree := (.branch false t96963 [(2,t96964),(6,t96965),(9,t96966)])
theorem t59448_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,0,5,6,0,2] [] [] t59448 = true := by
  dsimp only [t59448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96963_ok,t96964_ok,t96965_ok,t96966_ok]
  decide +kernel
def t59447 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59447_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,0,5,6,0,2] [] [] t59447 = true := by
  decide +kernel
def t59446 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59446_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,5,6,0,2] [9] [] t59446 = true := by
  decide +kernel
def t31494 : CertTree := (.dual 16 [(1,p 0x2641cc34d24418820c2),(1,p 0x2641cc34d24318818c2),(2,p 0x2239cc34b1c318818c2),(2,p 0x162108)] [])
theorem t31494_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,5,6,8,2] [] [] t31494 = true := by
  decide +kernel
def t31493 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31493_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,8,5,6,0,2] [] [] t31493 = true := by
  decide +kernel
def t31492 : CertTree := (.branch false t59476 [(2,t59477),(3,t59478),(6,t59479),(9,t59480)])
theorem t31492_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,0,5,6,0,2] [] [] t31492 = true := by
  dsimp only [t31492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59476_ok,t59477_ok,t59478_ok,t59479_ok,t59480_ok]
  decide +kernel
def t31491 : CertTree := (.branch false t59471 [(2,t59472),(4,t59473),(6,t59474),(9,t59475)])
theorem t31491_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,0,5,6,0,2] [] [] t31491 = true := by
  dsimp only [t31491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59471_ok,t59472_ok,t59473_ok,t59474_ok,t59475_ok]
  decide +kernel
def t31490 : CertTree := (.conflictDup 1 3 7 9)
theorem t31490_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,0,5,6,0,2] [] [] t31490 = true := by
  decide +kernel
def t31489 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31489_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,5,6,0,2] [8] [] t31489 = true := by
  decide +kernel
def t31488 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t31488_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,5,6,8,2] [] [] t31488 = true := by
  decide +kernel
def t31487 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t31487_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,8,5,6,0,2] [] [] t31487 = true := by
  decide +kernel
def t31486 : CertTree := (.branch false t59466 [(2,t59467),(3,t59468),(6,t59469),(9,t59470)])
theorem t31486_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,0,5,6,0,2] [] [] t31486 = true := by
  dsimp only [t31486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59466_ok,t59467_ok,t59468_ok,t59469_ok,t59470_ok]
  decide +kernel
def t31485 : CertTree := (.branch false t59461 [(2,t59462),(5,t59463),(6,t59464),(9,t59465)])
theorem t31485_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,0,5,6,0,2] [] [] t31485 = true := by
  dsimp only [t31485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59461_ok,t59462_ok,t59463_ok,t59464_ok,t59465_ok]
  decide +kernel
def t31484 : CertTree := (.conflictDup 1 3 7 9)
theorem t31484_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,0,5,6,0,2] [] [] t31484 = true := by
  decide +kernel
def t31483 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t31483_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,5,6,0,2] [8] [] t31483 = true := by
  decide +kernel
def t31482 : CertTree := (.branch false t59456 [(2,t59457),(4,t59458),(5,t59459),(6,t59460)])
theorem t31482_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,5,6,8,2] [] [] t31482 = true := by
  dsimp only [t31482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59456_ok,t59457_ok,t59458_ok,t59459_ok,t59460_ok]
  decide +kernel
def t31481 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t31481_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,8,5,6,0,2] [] [] t31481 = true := by
  decide +kernel
def t31480 : CertTree := (.branch false t59451 [(2,t59452),(4,t59453),(6,t59454),(9,t59455)])
theorem t31480_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,0,5,6,0,2] [] [] t31480 = true := by
  dsimp only [t31480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59451_ok,t59452_ok,t59453_ok,t59454_ok,t59455_ok]
  decide +kernel
def t31479 : CertTree := (.branch false t59446 [(2,t59447),(5,t59448),(6,t59449),(9,t59450)])
theorem t31479_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,0,5,6,0,2] [] [] t31479 = true := by
  dsimp only [t31479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59446_ok,t59447_ok,t59448_ok,t59449_ok,t59450_ok]
  decide +kernel
def t31478 : CertTree := (.conflictDup 1 3 7 9)
theorem t31478_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,0,5,6,0,2] [] [] t31478 = true := by
  decide +kernel
def t31477 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t31477_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,5,6,0,2] [8] [] t31477 = true := by
  decide +kernel
def t15665 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t15665_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,6,7,2] [] [] t15665 = true := by
  decide +kernel
def t15664 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15664_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,5,6,0,2] [] [] t15664 = true := by
  decide +kernel
def t15663 : CertTree := (.branch false t31489 [(2,t31490),(3,t31491),(4,t31492),(6,t31493),(9,t31494)])
theorem t15663_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,5,6,0,2] [] [] t15663 = true := by
  dsimp only [t15663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31489_ok,t31490_ok,t31491_ok,t31492_ok,t31493_ok,t31494_ok]
  decide +kernel
def t15662 : CertTree := (.branch false t31483 [(2,t31484),(3,t31485),(5,t31486),(6,t31487),(9,t31488)])
theorem t15662_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,5,6,0,2] [] [] t15662 = true := by
  dsimp only [t15662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31483_ok,t31484_ok,t31485_ok,t31486_ok,t31487_ok,t31488_ok]
  decide +kernel
def t15661 : CertTree := (.branch false t31477 [(2,t31478),(4,t31479),(5,t31480),(6,t31481),(9,t31482)])
theorem t15661_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,5,6,0,2] [] [] t15661 = true := by
  dsimp only [t15661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31477_ok,t31478_ok,t31479_ok,t31480_ok,t31481_ok,t31482_ok]
  decide +kernel
def t15660 : CertTree := (.conflictDup 0 3 7 9)
theorem t15660_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,5,6,0,2] [] [] t15660 = true := by
  decide +kernel
def t15659 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t15659_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,6,0,2] [7] [] t15659 = true := by
  decide +kernel
def t7241 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t7241_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,5,0,2] [6] [] t7241 = true := by
  decide +kernel
def t7239 : CertTree := (.branch false t15659 [(2,t15660),(3,t15661),(4,t15662),(5,t15663),(6,t15664),(9,t15665)])
theorem t7239_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,5,6,0,2] [] [] t7239 = true := by
  dsimp only [t7239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15659_ok,t15660_ok,t15661_ok,t15662_ok,t15663_ok,t15664_ok,t15665_ok]
  decide +kernel
end Pure12L85
