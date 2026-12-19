import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230419 : CertTree := (.conflictDup 1 3 5 9)
theorem t230419_ok : checkTreeNode 11 72 19 [1,7,18,6,11,9,4,10,2,3] [] [] t230419 = true := by
  decide +kernel
def t230418 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t230418_ok : checkTreeNode 11 72 19 [1,7,0,6,11,9,4,10,2,3] [18] [] t230418 = true := by
  decide +kernel
def t229998 : CertTree := (.branch false t230418 [(2,t230419)])
theorem t229998_ok : checkTreeNode 11 72 18 [1,7,0,6,11,9,4,10,2,3] [] [] t229998 = true := by
  dsimp only [t229998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230418_ok,t230419_ok]
  decide +kernel
def t229997 : CertTree := (.conflictDup 3 5 7 10)
theorem t229997_ok : checkTreeNode 11 72 18 [1,8,6,10,12,7,4,17,2,3] [13] [] t229997 = true := by
  decide +kernel
def t229996 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229996_ok : checkTreeNode 11 72 18 [1,8,6,10,12,7,4,0,2,3] [17,13] [] t229996 = true := by
  decide +kernel
def t228978 : CertTree := (.advance 3 5 t229998)
theorem t228978_ok : checkTreeNode 11 72 17 [1,7,0,6,11,9,4,10,2,3] [] [] t228978 = true := by
  dsimp only [t228978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229998_ok]
  decide +kernel
def t228977 : CertTree := (.conflictDup 4 7 7 10)
theorem t228977_ok : checkTreeNode 11 72 17 [1,8,6,12,10,7,4,16,2,3] [13] [] t228977 = true := by
  decide +kernel
def t228976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228976_ok : checkTreeNode 11 72 17 [1,8,6,12,10,7,4,0,2,3] [16,13] [] t228976 = true := by
  decide +kernel
def t228975 : CertTree := (.conflictDup 4 7 7 10)
theorem t228975_ok : checkTreeNode 11 72 17 [1,8,6,13,10,7,4,16,2,3] [12] [] t228975 = true := by
  decide +kernel
def t228974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228974_ok : checkTreeNode 11 72 17 [1,8,6,13,10,7,4,0,2,3] [16,12] [] t228974 = true := by
  decide +kernel
def t228973 : CertTree := (.branch false t229996 [(7,t229997)])
theorem t228973_ok : checkTreeNode 11 72 17 [1,8,6,10,12,7,4,0,2,3] [13] [] t228973 = true := by
  dsimp only [t228973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229996_ok,t229997_ok]
  decide +kernel
def t226734 : CertTree := (.advance 6 9 t228978)
theorem t226734_ok : checkTreeNode 11 72 16 [1,7,0,6,11,9,4,10,2,3] [] [] t226734 = true := by
  dsimp only [t226734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228978_ok]
  decide +kernel
def t226733 : CertTree := (.branch false t228976 [(7,t228977)])
theorem t226733_ok : checkTreeNode 11 72 16 [1,8,6,12,10,7,4,0,2,3] [13] [] t226733 = true := by
  dsimp only [t226733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228976_ok,t228977_ok]
  decide +kernel
def t226732 : CertTree := (.branch false t228974 [(7,t228975)])
theorem t226732_ok : checkTreeNode 11 72 16 [1,8,6,13,10,7,4,0,2,3] [12] [] t226732 = true := by
  dsimp only [t226732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228974_ok,t228975_ok]
  decide +kernel
def t226731 : CertTree := (.advance 2 4 t228973)
theorem t226731_ok : checkTreeNode 11 72 16 [1,8,6,10,12,7,4,0,2,3] [13] [] t226731 = true := by
  dsimp only [t226731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228973_ok]
  decide +kernel
def t222342 : CertTree := (.advance 7 10 t226734)
theorem t222342_ok : checkTreeNode 11 72 15 [1,7,0,6,11,9,4,10,2,3] [] [] t222342 = true := by
  dsimp only [t222342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226734_ok]
  decide +kernel
def t222341 : CertTree := (.advance 0 3 t226733)
theorem t222341_ok : checkTreeNode 11 72 15 [1,8,6,12,10,7,4,0,2,3] [13] [] t222341 = true := by
  dsimp only [t222341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226733_ok]
  decide +kernel
def t222340 : CertTree := (.advance 0 3 t226732)
theorem t222340_ok : checkTreeNode 11 72 15 [1,8,6,13,10,7,4,0,2,3] [12] [] t222340 = true := by
  dsimp only [t222340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226732_ok]
  decide +kernel
def t222339 : CertTree := (.advance 0 3 t226731)
theorem t222339_ok : checkTreeNode 11 72 15 [1,8,6,10,12,7,4,0,2,3] [13] [] t222339 = true := by
  dsimp only [t222339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226731_ok]
  decide +kernel
def t212170 : CertTree := (.conflictDup 3 5 6 10)
theorem t212170_ok : checkTreeNode 11 72 14 [1,8,0,6,13,7,4,10,2,3] [] [] t212170 = true := by
  decide +kernel
def t212169 : CertTree := (.conflictDup 2 4 6 10)
theorem t212169_ok : checkTreeNode 11 72 14 [1,8,13,6,0,7,4,10,2,3] [] [] t212169 = true := by
  decide +kernel
def t212168 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212168_ok : checkTreeNode 11 72 14 [1,8,0,6,0,7,4,10,2,3] [13] [] t212168 = true := by
  decide +kernel
def t212167 : CertTree := (.advance 6 8 t222342)
theorem t212167_ok : checkTreeNode 11 72 14 [1,7,0,6,11,9,4,10,2,3] [] [] t212167 = true := by
  dsimp only [t212167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222342_ok]
  decide +kernel
def t212166 : CertTree := (.conflictDup 1 3 7 9)
theorem t212166_ok : checkTreeNode 11 72 14 [1,9,6,8,0,7,4,13,2,3] [12] [] t212166 = true := by
  decide +kernel
def t212165 : CertTree := (.conflictDup 0 4 4 7)
theorem t212165_ok : checkTreeNode 11 72 14 [1,9,6,8,13,7,4,0,2,3] [12] [] t212165 = true := by
  decide +kernel
def t212164 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212164_ok : checkTreeNode 11 72 14 [1,9,6,8,0,7,4,0,2,3] [13,12] [] t212164 = true := by
  decide +kernel
def t212163 : CertTree := (.conflictDup 2 4 7 10)
theorem t212163_ok : checkTreeNode 11 72 14 [1,8,6,12,10,7,4,13,2,3] [] [] t212163 = true := by
  decide +kernel
def t212162 : CertTree := (.advance 1 3 t222341)
theorem t212162_ok : checkTreeNode 11 72 14 [1,8,6,12,10,7,4,0,2,3] [13] [] t212162 = true := by
  dsimp only [t212162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222341_ok]
  decide +kernel
def t212161 : CertTree := (.conflictDup 0 3 7 9)
theorem t212161_ok : checkTreeNode 11 72 14 [1,8,6,0,10,7,4,13,2,3] [12] [] t212161 = true := by
  decide +kernel
def t212160 : CertTree := (.advance 1 3 t222340)
theorem t212160_ok : checkTreeNode 11 72 14 [1,8,6,13,10,7,4,0,2,3] [12] [] t212160 = true := by
  dsimp only [t212160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222340_ok]
  decide +kernel
def t212159 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t212159_ok : checkTreeNode 11 72 14 [1,8,6,0,10,7,4,0,2,3] [13,12] [] t212159 = true := by
  decide +kernel
def t212158 : CertTree := (.conflictDup 0 3 7 9)
theorem t212158_ok : checkTreeNode 11 72 14 [1,8,6,10,12,7,4,13,2,3] [] [] t212158 = true := by
  decide +kernel
def t212157 : CertTree := (.advance 1 3 t222339)
theorem t212157_ok : checkTreeNode 11 72 14 [1,8,6,10,12,7,4,0,2,3] [13] [] t212157 = true := by
  dsimp only [t212157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222339_ok]
  decide +kernel
def t212156 : CertTree := (.conflictDup 0 3 7 9)
theorem t212156_ok : checkTreeNode 11 72 14 [1,8,6,10,0,7,4,13,2,3] [12] [] t212156 = true := by
  decide +kernel
def t212155 : CertTree := (.conflictDup 1 4 4 7)
theorem t212155_ok : checkTreeNode 11 72 14 [1,8,6,10,13,7,4,0,2,3] [12] [] t212155 = true := by
  decide +kernel
def t212154 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212154_ok : checkTreeNode 11 72 14 [1,8,6,10,0,7,4,0,2,3] [13,12] [] t212154 = true := by
  decide +kernel
def t192012 : CertTree := (.conflictDup 3 5 7 9)
theorem t192012_ok : checkTreeNode 11 72 13 [1,9,0,6,8,7,4,12,2,3] [] [] t192012 = true := by
  decide +kernel
def t192011 : CertTree := (.conflictDup 1 3 3 6)
theorem t192011_ok : checkTreeNode 11 72 13 [1,9,12,6,8,7,4,0,2,3] [] [] t192011 = true := by
  decide +kernel
def t192010 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t192010_ok : checkTreeNode 11 72 13 [1,9,0,6,8,7,4,0,2,3] [12] [] t192010 = true := by
  decide +kernel
def t192009 : CertTree := (.conflictDup 1 3 7 10)
theorem t192009_ok : checkTreeNode 11 72 13 [1,9,8,6,0,7,4,12,2,3] [] [] t192009 = true := by
  decide +kernel
def t192008 : CertTree := (.conflictDup 1 4 4 7)
theorem t192008_ok : checkTreeNode 11 72 13 [1,9,8,6,12,7,4,0,2,3] [] [] t192008 = true := by
  decide +kernel
def t192007 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t192007_ok : checkTreeNode 11 72 13 [1,9,8,6,0,7,4,0,2,3] [12] [] t192007 = true := by
  decide +kernel
def t192006 : CertTree := (.branch false t212168 [(2,t212169),(4,t212170)])
theorem t192006_ok : checkTreeNode 11 72 13 [1,8,0,6,0,7,4,10,2,3] [] [] t192006 = true := by
  dsimp only [t192006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212168_ok,t212169_ok,t212170_ok]
  decide +kernel
def t192005 : CertTree := (.conflictDup 4 6 7 10)
theorem t192005_ok : checkTreeNode 11 72 13 [1,8,0,6,10,7,4,12,2,3] [] [] t192005 = true := by
  decide +kernel
def t192004 : CertTree := (.conflictDup 0 3 4 7)
theorem t192004_ok : checkTreeNode 11 72 13 [1,8,12,6,10,7,4,0,2,3] [] [] t192004 = true := by
  decide +kernel
def t192003 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t192003_ok : checkTreeNode 11 72 13 [1,8,0,6,10,7,4,0,2,3] [12] [] t192003 = true := by
  decide +kernel
def t192002 : CertTree := (.conflictDup 1 3 6 9)
theorem t192002_ok : checkTreeNode 11 72 13 [1,8,10,6,0,7,4,12,2,3] [] [] t192002 = true := by
  decide +kernel
def t192001 : CertTree := (.conflictDup 0 3 4 6)
theorem t192001_ok : checkTreeNode 11 72 13 [1,8,10,6,12,7,4,0,2,3] [] [] t192001 = true := by
  decide +kernel
def t192000 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t192000_ok : checkTreeNode 11 72 13 [1,8,10,6,0,7,4,0,2,3] [12] [] t192000 = true := by
  decide +kernel
def t191999 : CertTree := (.conflictDup 4 6 7 10)
theorem t191999_ok : checkTreeNode 11 72 13 [1,8,0,6,7,10,4,12,2,3] [11] [] t191999 = true := by
  decide +kernel
def t191998 : CertTree := (.conflictDup 0 3 4 7)
theorem t191998_ok : checkTreeNode 11 72 13 [1,8,12,6,7,10,4,0,2,3] [11] [] t191998 = true := by
  decide +kernel
def t191997 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191997_ok : checkTreeNode 11 72 13 [1,8,0,6,7,10,4,0,2,3] [12,11] [] t191997 = true := by
  decide +kernel
def t191996 : CertTree := (.conflictDup 3 5 5 7)
theorem t191996_ok : checkTreeNode 11 72 13 [1,7,0,6,10,12,4,9,2,3] [] [] t191996 = true := by
  decide +kernel
def t191995 : CertTree := (.conflictDup 2 4 6 10)
theorem t191995_ok : checkTreeNode 11 72 13 [1,7,12,6,10,0,4,9,2,3] [] [] t191995 = true := by
  decide +kernel
def t191994 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191994_ok : checkTreeNode 11 72 13 [1,7,0,6,10,0,4,9,2,3] [12] [] t191994 = true := by
  decide +kernel
def t191993 : CertTree := (.advance 5 7 t212167)
theorem t191993_ok : checkTreeNode 11 72 13 [1,7,0,6,11,9,4,10,2,3] [] [] t191993 = true := by
  dsimp only [t191993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212167_ok]
  decide +kernel
def t191992 : CertTree := (.conflictDup 3 5 6 8)
theorem t191992_ok : checkTreeNode 11 72 13 [1,7,0,6,10,9,4,12,2,3] [11] [] t191992 = true := by
  decide +kernel
def t191991 : CertTree := (.conflictDup 1 3 4 6)
theorem t191991_ok : checkTreeNode 11 72 13 [1,7,12,6,10,9,4,0,2,3] [11] [] t191991 = true := by
  decide +kernel
def t191990 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191990_ok : checkTreeNode 11 72 13 [1,7,0,6,10,9,4,0,2,3] [12,11] [] t191990 = true := by
  decide +kernel
def t191989 : CertTree := (.conflictDup 1 3 7 10)
theorem t191989_ok : checkTreeNode 11 72 13 [1,7,10,6,0,9,4,12,2,3] [11] [] t191989 = true := by
  decide +kernel
def t191988 : CertTree := (.conflictDup 0 3 3 5)
theorem t191988_ok : checkTreeNode 11 72 13 [1,7,10,6,12,9,4,0,2,3] [11] [] t191988 = true := by
  decide +kernel
def t191987 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191987_ok : checkTreeNode 11 72 13 [1,7,10,6,0,9,4,0,2,3] [12,11] [] t191987 = true := by
  decide +kernel
def t191986 : CertTree := (.conflictDup 5 7 7 9)
theorem t191986_ok : checkTreeNode 11 72 13 [1,7,0,6,9,10,4,12,2,3] [11] [] t191986 = true := by
  decide +kernel
def t191985 : CertTree := (.conflictDup 1 3 4 6)
theorem t191985_ok : checkTreeNode 11 72 13 [1,7,12,6,9,10,4,0,2,3] [11] [] t191985 = true := by
  decide +kernel
def t191984 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191984_ok : checkTreeNode 11 72 13 [1,7,0,6,9,10,4,0,2,3] [12,11] [] t191984 = true := by
  decide +kernel
def t191983 : CertTree := (.conflictDup 2 4 7 9)
theorem t191983_ok : checkTreeNode 11 72 13 [1,9,6,8,0,7,4,12,2,3] [] [] t191983 = true := by
  decide +kernel
def t191982 : CertTree := (.conflictDup 1 4 4 7)
theorem t191982_ok : checkTreeNode 11 72 13 [1,9,6,8,12,7,4,0,2,3] [] [] t191982 = true := by
  decide +kernel
def t191981 : CertTree := (.branch false t212164 [(4,t212165),(7,t212166)])
theorem t191981_ok : checkTreeNode 11 72 13 [1,9,6,8,0,7,4,0,2,3] [12] [] t191981 = true := by
  dsimp only [t191981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212164_ok,t212165_ok,t212166_ok]
  decide +kernel
def t191980 : CertTree := (.conflictDup 4 6 7 10)
theorem t191980_ok : checkTreeNode 11 72 13 [1,8,6,0,10,7,4,12,2,3] [] [] t191980 = true := by
  decide +kernel
def t191979 : CertTree := (.branch false t212162 [(7,t212163)])
theorem t191979_ok : checkTreeNode 11 72 13 [1,8,6,12,10,7,4,0,2,3] [] [] t191979 = true := by
  dsimp only [t191979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212162_ok,t212163_ok]
  decide +kernel
def t191978 : CertTree := (.branch false t212159 [(3,t212160),(7,t212161)])
theorem t191978_ok : checkTreeNode 11 72 13 [1,8,6,0,10,7,4,0,2,3] [12] [] t191978 = true := by
  dsimp only [t191978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212159_ok,t212160_ok,t212161_ok]
  decide +kernel
def t191977 : CertTree := (.conflictDup 1 3 7 9)
theorem t191977_ok : checkTreeNode 11 72 13 [1,8,6,10,0,7,4,12,2,3] [] [] t191977 = true := by
  decide +kernel
def t191976 : CertTree := (.branch false t212157 [(7,t212158)])
theorem t191976_ok : checkTreeNode 11 72 13 [1,8,6,10,12,7,4,0,2,3] [] [] t191976 = true := by
  dsimp only [t191976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212157_ok,t212158_ok]
  decide +kernel
def t191975 : CertTree := (.branch false t212154 [(4,t212155),(7,t212156)])
theorem t191975_ok : checkTreeNode 11 72 13 [1,8,6,10,0,7,4,0,2,3] [12] [] t191975 = true := by
  dsimp only [t191975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212154_ok,t212155_ok,t212156_ok]
  decide +kernel
def t162690 : CertTree := (.branch false t192010 [(2,t192011),(7,t192012)])
theorem t162690_ok : checkTreeNode 11 72 12 [1,9,0,6,8,7,4,0,2,3] [] [] t162690 = true := by
  dsimp only [t162690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192010_ok,t192011_ok,t192012_ok]
  decide +kernel
def t162689 : CertTree := (.branch false t192007 [(4,t192008),(7,t192009)])
theorem t162689_ok : checkTreeNode 11 72 12 [1,9,8,6,0,7,4,0,2,3] [] [] t162689 = true := by
  dsimp only [t162689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192007_ok,t192008_ok,t192009_ok]
  decide +kernel
def t162688 : CertTree := (.advance 7 9 t192006)
theorem t162688_ok : checkTreeNode 11 72 12 [1,8,0,6,0,7,4,10,2,3] [] [] t162688 = true := by
  dsimp only [t162688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192006_ok]
  decide +kernel
def t162687 : CertTree := (.branch false t192003 [(2,t192004),(7,t192005)])
theorem t162687_ok : checkTreeNode 11 72 12 [1,8,0,6,10,7,4,0,2,3] [] [] t162687 = true := by
  dsimp only [t162687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192003_ok,t192004_ok,t192005_ok]
  decide +kernel
def t162686 : CertTree := (.branch false t192000 [(4,t192001),(7,t192002)])
theorem t162686_ok : checkTreeNode 11 72 12 [1,8,10,6,0,7,4,0,2,3] [] [] t162686 = true := by
  dsimp only [t162686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192000_ok,t192001_ok,t192002_ok]
  decide +kernel
def t162685 : CertTree := (.conflictDup 3 5 7 9)
theorem t162685_ok : checkTreeNode 11 72 12 [1,9,0,6,7,8,4,11,2,3] [] [] t162685 = true := by
  decide +kernel
def t162684 : CertTree := (.conflictDup 0 3 3 6)
theorem t162684_ok : checkTreeNode 11 72 12 [1,9,11,6,7,8,4,0,2,3] [] [] t162684 = true := by
  decide +kernel
def t162683 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t162683_ok : checkTreeNode 11 72 12 [1,9,0,6,7,8,4,0,2,3] [11] [] t162683 = true := by
  decide +kernel
def t162682 : CertTree := (.conflictDup 3 5 7 9)
theorem t162682_ok : checkTreeNode 11 72 12 [1,9,8,6,7,0,4,11,2,3] [] [] t162682 = true := by
  decide +kernel
def t162681 : CertTree := (.conflictDup 0 3 4 6)
theorem t162681_ok : checkTreeNode 11 72 12 [1,9,8,6,7,11,4,0,2,3] [] [] t162681 = true := by
  decide +kernel
def t162680 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162680_ok : checkTreeNode 11 72 12 [1,9,8,6,7,0,4,0,2,3] [11] [] t162680 = true := by
  decide +kernel
def t162679 : CertTree := (.conflictDup 5 7 7 10)
theorem t162679_ok : checkTreeNode 11 72 12 [1,8,0,6,7,11,4,10,2,3] [] [] t162679 = true := by
  decide +kernel
def t162678 : CertTree := (.conflictDup 1 3 6 10)
theorem t162678_ok : checkTreeNode 11 72 12 [1,8,11,6,7,0,4,10,2,3] [] [] t162678 = true := by
  decide +kernel
def t162677 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162677_ok : checkTreeNode 11 72 12 [1,8,0,6,7,0,4,10,2,3] [11] [] t162677 = true := by
  decide +kernel
def t162676 : CertTree := (.conflictDup 3 5 7 9)
theorem t162676_ok : checkTreeNode 11 72 12 [1,8,0,6,7,10,4,11,2,3] [] [] t162676 = true := by
  decide +kernel
def t162675 : CertTree := (.conflictDup 2 4 4 6)
theorem t162675_ok : checkTreeNode 11 72 12 [1,8,11,6,7,10,4,0,2,3] [] [] t162675 = true := by
  decide +kernel
def t162674 : CertTree := (.branch false t191997 [(2,t191998),(7,t191999)])
theorem t162674_ok : checkTreeNode 11 72 12 [1,8,0,6,7,10,4,0,2,3] [11] [] t162674 = true := by
  dsimp only [t162674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191997_ok,t191998_ok,t191999_ok]
  decide +kernel
def t162673 : CertTree := (.conflictDup 2 4 7 10)
theorem t162673_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,4,11,2,3] [] [] t162673 = true := by
  decide +kernel
def t162672 : CertTree := (.conflictDup 1 3 4 6)
theorem t162672_ok : checkTreeNode 11 72 12 [1,8,10,6,7,11,4,0,2,3] [] [] t162672 = true := by
  decide +kernel
def t162671 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162671_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,4,0,2,3] [11] [] t162671 = true := by
  decide +kernel
def t162670 : CertTree := (.conflictDup 1 3 7 10)
theorem t162670_ok : checkTreeNode 11 72 12 [1,9,7,6,0,8,4,11,2,3] [] [] t162670 = true := by
  decide +kernel
def t162669 : CertTree := (.conflictDup 0 4 4 7)
theorem t162669_ok : checkTreeNode 11 72 12 [1,9,7,6,11,8,4,0,2,3] [] [] t162669 = true := by
  decide +kernel
def t162668 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162668_ok : checkTreeNode 11 72 12 [1,9,7,6,0,8,4,0,2,3] [11] [] t162668 = true := by
  decide +kernel
def t162667 : CertTree := (.conflictDup 1 3 7 10)
theorem t162667_ok : checkTreeNode 11 72 12 [1,9,7,6,8,0,4,11,2,3] [] [] t162667 = true := by
  decide +kernel
def t162666 : CertTree := (.conflictDup 0 4 4 7)
theorem t162666_ok : checkTreeNode 11 72 12 [1,9,7,6,8,11,4,0,2,3] [] [] t162666 = true := by
  decide +kernel
def t162665 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162665_ok : checkTreeNode 11 72 12 [1,9,7,6,8,0,4,0,2,3] [11] [] t162665 = true := by
  decide +kernel
def t162664 : CertTree := (.conflictDup 0 3 7 10)
theorem t162664_ok : checkTreeNode 11 72 12 [1,8,7,6,0,10,4,11,2,3] [] [] t162664 = true := by
  decide +kernel
def t162663 : CertTree := (.conflictDup 1 4 4 6)
theorem t162663_ok : checkTreeNode 11 72 12 [1,8,7,6,11,10,4,0,2,3] [] [] t162663 = true := by
  decide +kernel
def t162662 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162662_ok : checkTreeNode 11 72 12 [1,8,7,6,0,10,4,0,2,3] [11] [] t162662 = true := by
  decide +kernel
def t162661 : CertTree := (.branch false t191994 [(2,t191995),(5,t191996)])
theorem t162661_ok : checkTreeNode 11 72 12 [1,7,0,6,10,0,4,9,2,3] [] [] t162661 = true := by
  dsimp only [t162661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191994_ok,t191995_ok,t191996_ok]
  decide +kernel
def t162660 : CertTree := (.advance 7 9 t191993)
theorem t162660_ok : checkTreeNode 11 72 12 [1,7,0,6,11,9,4,10,2,3] [] [] t162660 = true := by
  dsimp only [t162660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191993_ok]
  decide +kernel
def t162659 : CertTree := (.conflictDup 0 3 6 10)
theorem t162659_ok : checkTreeNode 11 72 12 [1,7,11,6,0,9,4,10,2,3] [] [] t162659 = true := by
  decide +kernel
def t162658 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162658_ok : checkTreeNode 11 72 12 [1,7,0,6,0,9,4,10,2,3] [11] [] t162658 = true := by
  decide +kernel
def t162657 : CertTree := (.conflictDup 3 5 7 10)
theorem t162657_ok : checkTreeNode 11 72 12 [1,7,0,6,10,9,4,11,2,3] [] [] t162657 = true := by
  decide +kernel
def t162656 : CertTree := (.conflictDup 0 3 4 6)
theorem t162656_ok : checkTreeNode 11 72 12 [1,7,11,6,10,9,4,0,2,3] [] [] t162656 = true := by
  decide +kernel
def t162655 : CertTree := (.branch false t191990 [(2,t191991),(7,t191992)])
theorem t162655_ok : checkTreeNode 11 72 12 [1,7,0,6,10,9,4,0,2,3] [11] [] t162655 = true := by
  dsimp only [t162655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191990_ok,t191991_ok,t191992_ok]
  decide +kernel
def t162654 : CertTree := (.conflictDup 2 4 7 10)
theorem t162654_ok : checkTreeNode 11 72 12 [1,7,10,6,0,9,4,11,2,3] [] [] t162654 = true := by
  decide +kernel
def t162653 : CertTree := (.conflictDup 0 4 4 7)
theorem t162653_ok : checkTreeNode 11 72 12 [1,7,10,6,11,9,4,0,2,3] [] [] t162653 = true := by
  decide +kernel
def t162652 : CertTree := (.branch false t191987 [(4,t191988),(7,t191989)])
theorem t162652_ok : checkTreeNode 11 72 12 [1,7,10,6,0,9,4,0,2,3] [11] [] t162652 = true := by
  dsimp only [t162652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191987_ok,t191988_ok,t191989_ok]
  decide +kernel
def t162651 : CertTree := (.conflictDup 3 5 6 8)
theorem t162651_ok : checkTreeNode 11 72 12 [1,7,0,6,9,10,4,11,2,3] [] [] t162651 = true := by
  decide +kernel
def t162650 : CertTree := (.conflictDup 0 3 4 6)
theorem t162650_ok : checkTreeNode 11 72 12 [1,7,11,6,9,10,4,0,2,3] [] [] t162650 = true := by
  decide +kernel
def t162649 : CertTree := (.branch false t191984 [(2,t191985),(7,t191986)])
theorem t162649_ok : checkTreeNode 11 72 12 [1,7,0,6,9,10,4,0,2,3] [11] [] t162649 = true := by
  dsimp only [t162649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191984_ok,t191985_ok,t191986_ok]
  decide +kernel
def t162648 : CertTree := (.conflictDup 2 4 7 10)
theorem t162648_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,4,11,2,3] [] [] t162648 = true := by
  decide +kernel
def t162647 : CertTree := (.conflictDup 3 5 5 7)
theorem t162647_ok : checkTreeNode 11 72 12 [1,7,10,6,9,11,4,0,2,3] [] [] t162647 = true := by
  decide +kernel
def t162646 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162646_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,4,0,2,3] [11] [] t162646 = true := by
  decide +kernel
def t162645 : CertTree := (.conflictDup 3 5 6 8)
theorem t162645_ok : checkTreeNode 11 72 12 [1,7,0,6,9,0,4,11,2,3] [10] [] t162645 = true := by
  decide +kernel
def t162644 : CertTree := (.conflictDup 3 5 5 7)
theorem t162644_ok : checkTreeNode 11 72 12 [1,7,0,6,9,11,4,0,2,3] [10] [] t162644 = true := by
  decide +kernel
def t162643 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162643_ok : checkTreeNode 11 72 12 [1,7,11,6,9,0,4,0,2,3] [10] [] t162643 = true := by
  decide +kernel
def t162642 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162642_ok : checkTreeNode 11 72 12 [1,7,0,6,9,0,4,0,2,3] [11,10] [] t162642 = true := by
  decide +kernel
def t162641 : CertTree := (.conflictDup 1 3 7 10)
theorem t162641_ok : checkTreeNode 11 72 12 [1,7,9,6,0,10,4,11,2,3] [] [] t162641 = true := by
  decide +kernel
def t162640 : CertTree := (.conflictDup 0 3 3 5)
theorem t162640_ok : checkTreeNode 11 72 12 [1,7,9,6,11,10,4,0,2,3] [] [] t162640 = true := by
  decide +kernel
def t162639 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162639_ok : checkTreeNode 11 72 12 [1,7,9,6,0,10,4,0,2,3] [11] [] t162639 = true := by
  decide +kernel
def t162638 : CertTree := (.branch false t191981 [(4,t191982),(7,t191983)])
theorem t162638_ok : checkTreeNode 11 72 12 [1,9,6,8,0,7,4,0,2,3] [] [] t162638 = true := by
  dsimp only [t162638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191981_ok,t191982_ok,t191983_ok]
  decide +kernel
def t162637 : CertTree := (.branch false t191978 [(3,t191979),(7,t191980)])
theorem t162637_ok : checkTreeNode 11 72 12 [1,8,6,0,10,7,4,0,2,3] [] [] t162637 = true := by
  dsimp only [t162637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191978_ok,t191979_ok,t191980_ok]
  decide +kernel
def t162636 : CertTree := (.branch false t191975 [(4,t191976),(7,t191977)])
theorem t162636_ok : checkTreeNode 11 72 12 [1,8,6,10,0,7,4,0,2,3] [] [] t162636 = true := by
  dsimp only [t162636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191975_ok,t191976_ok,t191977_ok]
  decide +kernel
def t162635 : CertTree := (.conflictDup 2 4 7 10)
theorem t162635_ok : checkTreeNode 11 72 12 [1,8,6,10,7,0,4,11,2,3] [] [] t162635 = true := by
  decide +kernel
def t162634 : CertTree := (.conflictDup 0 3 5 7)
theorem t162634_ok : checkTreeNode 11 72 12 [1,8,6,10,7,11,4,0,2,3] [] [] t162634 = true := by
  decide +kernel
def t162633 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162633_ok : checkTreeNode 11 72 12 [1,8,6,10,7,0,4,0,2,3] [11] [] t162633 = true := by
  decide +kernel
def t162632 : CertTree := (.conflictDup 0 3 7 10)
theorem t162632_ok : checkTreeNode 11 72 12 [1,9,6,7,0,8,4,11,2,3] [] [] t162632 = true := by
  decide +kernel
def t162631 : CertTree := (.conflictDup 0 4 4 7)
theorem t162631_ok : checkTreeNode 11 72 12 [1,9,6,7,11,8,4,0,2,3] [] [] t162631 = true := by
  decide +kernel
def t162630 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162630_ok : checkTreeNode 11 72 12 [1,9,6,7,0,8,4,0,2,3] [11] [] t162630 = true := by
  decide +kernel
def t162629 : CertTree := (.conflictDup 2 4 7 9)
theorem t162629_ok : checkTreeNode 11 72 12 [1,8,6,7,10,0,4,11,2,3] [] [] t162629 = true := by
  decide +kernel
def t162628 : CertTree := (.conflictDup 0 3 5 7)
theorem t162628_ok : checkTreeNode 11 72 12 [1,8,6,7,10,11,4,0,2,3] [] [] t162628 = true := by
  decide +kernel
def t162627 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162627_ok : checkTreeNode 11 72 12 [1,8,6,7,10,0,4,0,2,3] [11] [] t162627 = true := by
  decide +kernel
def t162626 : CertTree := (.conflictDup 2 4 7 10)
theorem t162626_ok : checkTreeNode 11 72 12 [1,7,6,10,9,0,4,11,2,3] [] [] t162626 = true := by
  decide +kernel
def t162625 : CertTree := (.conflictDup 0 4 4 7)
theorem t162625_ok : checkTreeNode 11 72 12 [1,7,6,10,9,11,4,0,2,3] [] [] t162625 = true := by
  decide +kernel
def t162624 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162624_ok : checkTreeNode 11 72 12 [1,7,6,10,9,0,4,0,2,3] [11] [] t162624 = true := by
  decide +kernel
def t162623 : CertTree := (.conflictDup 1 3 7 9)
theorem t162623_ok : checkTreeNode 11 72 12 [1,7,6,9,10,0,4,11,2,3] [] [] t162623 = true := by
  decide +kernel
def t162622 : CertTree := (.conflictDup 2 4 5 7)
theorem t162622_ok : checkTreeNode 11 72 12 [1,7,6,9,10,11,4,0,2,3] [] [] t162622 = true := by
  decide +kernel
def t162621 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162621_ok : checkTreeNode 11 72 12 [1,7,6,9,10,0,4,0,2,3] [11] [] t162621 = true := by
  decide +kernel
def t126247 : CertTree := (.advance 5 7 t162690)
theorem t126247_ok : checkTreeNode 11 72 11 [1,9,0,6,8,7,4,0,2,3] [] [] t126247 = true := by
  dsimp only [t126247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162690_ok]
  decide +kernel
def t126246 : CertTree := (.conflictDup 3 5 7 10)
theorem t126246_ok : checkTreeNode 11 72 11 [1,0,8,6,9,7,4,10,2,3] [] [] t126246 = true := by
  decide +kernel
def t126245 : CertTree := (.conflictDup 0 2 5 7)
theorem t126245_ok : checkTreeNode 11 72 11 [1,10,8,6,9,7,4,0,2,3] [] [] t126245 = true := by
  decide +kernel
def t126244 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126244_ok : checkTreeNode 11 72 11 [1,0,8,6,9,7,4,0,2,3] [10] [] t126244 = true := by
  decide +kernel
def t126243 : CertTree := (.advance 5 7 t162689)
theorem t126243_ok : checkTreeNode 11 72 11 [1,9,8,6,0,7,4,0,2,3] [] [] t126243 = true := by
  dsimp only [t126243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162689_ok]
  decide +kernel
def t126242 : CertTree := (.advance 5 7 t162688)
theorem t126242_ok : checkTreeNode 11 72 11 [1,8,0,6,0,7,4,10,2,3] [] [] t126242 = true := by
  dsimp only [t126242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162688_ok]
  decide +kernel
def t126241 : CertTree := (.advance 5 7 t162687)
theorem t126241_ok : checkTreeNode 11 72 11 [1,8,0,6,10,7,4,0,2,3] [] [] t126241 = true := by
  dsimp only [t126241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162687_ok]
  decide +kernel
def t126240 : CertTree := (.advance 5 7 t162686)
theorem t126240_ok : checkTreeNode 11 72 11 [1,8,10,6,0,7,4,0,2,3] [] [] t126240 = true := by
  dsimp only [t126240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162686_ok]
  decide +kernel
def t126239 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t126239_ok : checkTreeNode 11 72 11 [1,8,0,6,0,7,4,0,2,3] [10] [] t126239 = true := by
  decide +kernel
def t126238 : CertTree := (.branch false t162683 [(2,t162684),(7,t162685)])
theorem t126238_ok : checkTreeNode 11 72 11 [1,9,0,6,7,8,4,0,2,3] [] [] t126238 = true := by
  dsimp only [t126238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162683_ok,t162684_ok,t162685_ok]
  decide +kernel
def t126237 : CertTree := (.branch false t162680 [(5,t162681),(7,t162682)])
theorem t126237_ok : checkTreeNode 11 72 11 [1,9,8,6,7,0,4,0,2,3] [] [] t126237 = true := by
  dsimp only [t126237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162680_ok,t162681_ok,t162682_ok]
  decide +kernel
def t126236 : CertTree := (.branch false t162677 [(2,t162678),(5,t162679)])
theorem t126236_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,4,10,2,3] [] [] t126236 = true := by
  dsimp only [t126236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162677_ok,t162678_ok,t162679_ok]
  decide +kernel
def t126235 : CertTree := (.branch false t162674 [(2,t162675),(7,t162676)])
theorem t126235_ok : checkTreeNode 11 72 11 [1,8,0,6,7,10,4,0,2,3] [] [] t126235 = true := by
  dsimp only [t126235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162674_ok,t162675_ok,t162676_ok]
  decide +kernel
def t126234 : CertTree := (.branch false t162671 [(5,t162672),(7,t162673)])
theorem t126234_ok : checkTreeNode 11 72 11 [1,8,10,6,7,0,4,0,2,3] [] [] t126234 = true := by
  dsimp only [t126234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162671_ok,t162672_ok,t162673_ok]
  decide +kernel
def t126233 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t126233_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,4,0,2,3] [10] [] t126233 = true := by
  decide +kernel
def t126232 : CertTree := (.conflictDup 3 5 7 10)
theorem t126232_ok : checkTreeNode 11 72 11 [1,0,7,6,9,8,4,10,2,3] [] [] t126232 = true := by
  decide +kernel
def t126231 : CertTree := (.conflictDup 1 3 4 6)
theorem t126231_ok : checkTreeNode 11 72 11 [1,10,7,6,9,8,4,0,2,3] [] [] t126231 = true := by
  decide +kernel
def t126230 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126230_ok : checkTreeNode 11 72 11 [1,0,7,6,9,8,4,0,2,3] [10] [] t126230 = true := by
  decide +kernel
def t126229 : CertTree := (.branch false t162668 [(4,t162669),(7,t162670)])
theorem t126229_ok : checkTreeNode 11 72 11 [1,9,7,6,0,8,4,0,2,3] [] [] t126229 = true := by
  dsimp only [t126229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162668_ok,t162669_ok,t162670_ok]
  decide +kernel
def t126228 : CertTree := (.branch false t162665 [(5,t162666),(7,t162667)])
theorem t126228_ok : checkTreeNode 11 72 11 [1,9,7,6,8,0,4,0,2,3] [] [] t126228 = true := by
  dsimp only [t126228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162665_ok,t162666_ok,t162667_ok]
  decide +kernel
def t126227 : CertTree := (.conflictDup 1 3 7 10)
theorem t126227_ok : checkTreeNode 11 72 11 [1,8,7,6,0,0,4,10,2,3] [] [] t126227 = true := by
  decide +kernel
def t126226 : CertTree := (.branch false t162662 [(4,t162663),(7,t162664)])
theorem t126226_ok : checkTreeNode 11 72 11 [1,8,7,6,0,10,4,0,2,3] [] [] t126226 = true := by
  dsimp only [t126226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162662_ok,t162663_ok,t162664_ok]
  decide +kernel
def t126225 : CertTree := (.conflictDup 0 3 3 5)
theorem t126225_ok : checkTreeNode 11 72 11 [1,8,7,6,10,0,4,0,2,3] [] [] t126225 = true := by
  decide +kernel
def t126224 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126224_ok : checkTreeNode 11 72 11 [1,8,7,6,0,0,4,0,2,3] [10] [] t126224 = true := by
  decide +kernel
def t126223 : CertTree := (.conflictDup 5 7 7 10)
theorem t126223_ok : checkTreeNode 11 72 11 [1,7,0,6,0,10,4,9,2,3] [] [] t126223 = true := by
  decide +kernel
def t126222 : CertTree := (.advance 7 9 t162661)
theorem t126222_ok : checkTreeNode 11 72 11 [1,7,0,6,10,0,4,9,2,3] [] [] t126222 = true := by
  dsimp only [t126222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162661_ok]
  decide +kernel
def t126221 : CertTree := (.conflictDup 0 3 6 10)
theorem t126221_ok : checkTreeNode 11 72 11 [1,7,10,6,0,0,4,9,2,3] [] [] t126221 = true := by
  decide +kernel
def t126220 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126220_ok : checkTreeNode 11 72 11 [1,7,0,6,0,0,4,9,2,3] [10] [] t126220 = true := by
  decide +kernel
def t126219 : CertTree := (.branch false t162658 [(2,t162659),(4,t162660)])
theorem t126219_ok : checkTreeNode 11 72 11 [1,7,0,6,0,9,4,10,2,3] [] [] t126219 = true := by
  dsimp only [t126219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162658_ok,t162659_ok,t162660_ok]
  decide +kernel
def t126218 : CertTree := (.branch false t162655 [(2,t162656),(7,t162657)])
theorem t126218_ok : checkTreeNode 11 72 11 [1,7,0,6,10,9,4,0,2,3] [] [] t126218 = true := by
  dsimp only [t126218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162655_ok,t162656_ok,t162657_ok]
  decide +kernel
def t126217 : CertTree := (.branch false t162652 [(4,t162653),(7,t162654)])
theorem t126217_ok : checkTreeNode 11 72 11 [1,7,10,6,0,9,4,0,2,3] [] [] t126217 = true := by
  dsimp only [t126217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162652_ok,t162653_ok,t162654_ok]
  decide +kernel
def t126216 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t126216_ok : checkTreeNode 11 72 11 [1,7,0,6,0,9,4,0,2,3] [10] [] t126216 = true := by
  decide +kernel
def t126215 : CertTree := (.conflictDup 3 5 7 10)
theorem t126215_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,4,10,2,3] [] [] t126215 = true := by
  decide +kernel
def t126214 : CertTree := (.branch false t162649 [(2,t162650),(7,t162651)])
theorem t126214_ok : checkTreeNode 11 72 11 [1,7,0,6,9,10,4,0,2,3] [] [] t126214 = true := by
  dsimp only [t126214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162649_ok,t162650_ok,t162651_ok]
  decide +kernel
def t126213 : CertTree := (.branch false t162646 [(5,t162647),(7,t162648)])
theorem t126213_ok : checkTreeNode 11 72 11 [1,7,10,6,9,0,4,0,2,3] [] [] t126213 = true := by
  dsimp only [t126213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162646_ok,t162647_ok,t162648_ok]
  decide +kernel
def t126212 : CertTree := (.branch false t162642 [(2,t162643),(5,t162644),(7,t162645)])
theorem t126212_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,4,0,2,3] [10] [] t126212 = true := by
  dsimp only [t126212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162642_ok,t162643_ok,t162644_ok,t162645_ok]
  decide +kernel
def t126211 : CertTree := (.conflictDup 2 4 7 10)
theorem t126211_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,4,10,2,3] [] [] t126211 = true := by
  decide +kernel
def t126210 : CertTree := (.branch false t162639 [(4,t162640),(7,t162641)])
theorem t126210_ok : checkTreeNode 11 72 11 [1,7,9,6,0,10,4,0,2,3] [] [] t126210 = true := by
  dsimp only [t126210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162639_ok,t162640_ok,t162641_ok]
  decide +kernel
def t126209 : CertTree := (.conflictDup 1 3 3 5)
theorem t126209_ok : checkTreeNode 11 72 11 [1,7,9,6,10,0,4,0,2,3] [] [] t126209 = true := by
  decide +kernel
def t126208 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126208_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,4,0,2,3] [10] [] t126208 = true := by
  decide +kernel
def t126207 : CertTree := (.conflictDup 4 6 6 9)
theorem t126207_ok : checkTreeNode 11 72 11 [1,0,6,8,9,7,4,10,2,3] [] [] t126207 = true := by
  decide +kernel
def t126206 : CertTree := (.conflictDup 0 2 5 7)
theorem t126206_ok : checkTreeNode 11 72 11 [1,10,6,8,9,7,4,0,2,3] [] [] t126206 = true := by
  decide +kernel
def t126205 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126205_ok : checkTreeNode 11 72 11 [1,0,6,8,9,7,4,0,2,3] [10] [] t126205 = true := by
  decide +kernel
def t126204 : CertTree := (.advance 5 7 t162638)
theorem t126204_ok : checkTreeNode 11 72 11 [1,9,6,8,0,7,4,0,2,3] [] [] t126204 = true := by
  dsimp only [t126204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162638_ok]
  decide +kernel
def t126203 : CertTree := (.conflictDup 0 3 7 10)
theorem t126203_ok : checkTreeNode 11 72 11 [1,8,6,0,0,7,4,10,2,3] [] [] t126203 = true := by
  decide +kernel
def t126202 : CertTree := (.advance 5 7 t162637)
theorem t126202_ok : checkTreeNode 11 72 11 [1,8,6,0,10,7,4,0,2,3] [] [] t126202 = true := by
  dsimp only [t126202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162637_ok]
  decide +kernel
def t126201 : CertTree := (.advance 5 7 t162636)
theorem t126201_ok : checkTreeNode 11 72 11 [1,8,6,10,0,7,4,0,2,3] [] [] t126201 = true := by
  dsimp only [t126201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162636_ok]
  decide +kernel
def t126200 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t126200_ok : checkTreeNode 11 72 11 [1,8,6,0,0,7,4,0,2,3] [10] [] t126200 = true := by
  decide +kernel
def t126199 : CertTree := (.conflictDup 4 6 7 10)
theorem t126199_ok : checkTreeNode 11 72 11 [1,0,6,0,7,8,4,10,2,3] [9] [] t126199 = true := by
  decide +kernel
def t126198 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126198_ok : checkTreeNode 11 72 11 [1,0,6,10,7,8,4,0,2,3] [9] [] t126198 = true := by
  decide +kernel
def t126197 : CertTree := (.dual 5 [(1,p 0x152507162106),(2,p 0x2108)] [])
theorem t126197_ok : checkTreeNode 11 72 11 [1,10,6,0,7,8,4,0,2,3] [9] [] t126197 = true := by
  decide +kernel
def t126196 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t126196_ok : checkTreeNode 11 72 11 [1,0,6,0,7,8,4,0,2,3] [10,9] [] t126196 = true := by
  decide +kernel
def t126195 : CertTree := (.conflictDup 3 5 7 10)
theorem t126195_ok : checkTreeNode 11 72 11 [1,0,6,8,7,9,4,10,2,3] [] [] t126195 = true := by
  decide +kernel
def t126194 : CertTree := (.conflictDup 1 3 4 6)
theorem t126194_ok : checkTreeNode 11 72 11 [1,10,6,8,7,9,4,0,2,3] [] [] t126194 = true := by
  decide +kernel
def t126193 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126193_ok : checkTreeNode 11 72 11 [1,0,6,8,7,9,4,0,2,3] [10] [] t126193 = true := by
  decide +kernel
def t126192 : CertTree := (.conflictDup 0 3 7 10)
theorem t126192_ok : checkTreeNode 11 72 11 [1,8,6,0,7,0,4,10,2,3] [] [] t126192 = true := by
  decide +kernel
def t126191 : CertTree := (.conflictDup 1 3 5 7)
theorem t126191_ok : checkTreeNode 11 72 11 [1,8,6,0,7,10,4,0,2,3] [] [] t126191 = true := by
  decide +kernel
def t126190 : CertTree := (.branch false t162633 [(5,t162634),(7,t162635)])
theorem t126190_ok : checkTreeNode 11 72 11 [1,8,6,10,7,0,4,0,2,3] [] [] t126190 = true := by
  dsimp only [t126190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162633_ok,t162634_ok,t162635_ok]
  decide +kernel
def t126189 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t126189_ok : checkTreeNode 11 72 11 [1,8,6,0,7,0,4,0,2,3] [10] [] t126189 = true := by
  decide +kernel
def t126188 : CertTree := (.conflictDup 5 7 7 9)
theorem t126188_ok : checkTreeNode 11 72 11 [1,0,6,7,9,8,4,10,2,3] [] [] t126188 = true := by
  decide +kernel
def t126187 : CertTree := (.conflictDup 0 3 4 6)
theorem t126187_ok : checkTreeNode 11 72 11 [1,10,6,7,9,8,4,0,2,3] [] [] t126187 = true := by
  decide +kernel
def t126186 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126186_ok : checkTreeNode 11 72 11 [1,0,6,7,9,8,4,0,2,3] [10] [] t126186 = true := by
  decide +kernel
def t126185 : CertTree := (.branch false t162630 [(4,t162631),(7,t162632)])
theorem t126185_ok : checkTreeNode 11 72 11 [1,9,6,7,0,8,4,0,2,3] [] [] t126185 = true := by
  dsimp only [t126185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162630_ok,t162631_ok,t162632_ok]
  decide +kernel
def t126184 : CertTree := (.conflictDup 0 3 7 10)
theorem t126184_ok : checkTreeNode 11 72 11 [1,8,6,7,0,0,4,10,2,3] [] [] t126184 = true := by
  decide +kernel
def t126183 : CertTree := (.conflictDup 1 3 5 7)
theorem t126183_ok : checkTreeNode 11 72 11 [1,8,6,7,0,10,4,0,2,3] [] [] t126183 = true := by
  decide +kernel
def t126182 : CertTree := (.branch false t162627 [(5,t162628),(7,t162629)])
theorem t126182_ok : checkTreeNode 11 72 11 [1,8,6,7,10,0,4,0,2,3] [] [] t126182 = true := by
  dsimp only [t126182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162627_ok,t162628_ok,t162629_ok]
  decide +kernel
def t126181 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126181_ok : checkTreeNode 11 72 11 [1,8,6,7,0,0,4,0,2,3] [10] [] t126181 = true := by
  decide +kernel
def t126180 : CertTree := (.conflictDup 0 3 6 8)
theorem t126180_ok : checkTreeNode 11 72 11 [1,7,6,0,9,0,4,10,2,3] [] [] t126180 = true := by
  decide +kernel
def t126179 : CertTree := (.conflictDup 0 3 5 7)
theorem t126179_ok : checkTreeNode 11 72 11 [1,7,6,0,9,10,4,0,2,3] [] [] t126179 = true := by
  decide +kernel
def t126178 : CertTree := (.branch false t162624 [(5,t162625),(7,t162626)])
theorem t126178_ok : checkTreeNode 11 72 11 [1,7,6,10,9,0,4,0,2,3] [] [] t126178 = true := by
  dsimp only [t126178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162624_ok,t162625_ok,t162626_ok]
  decide +kernel
def t126177 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t126177_ok : checkTreeNode 11 72 11 [1,7,6,0,9,0,4,0,2,3] [10] [] t126177 = true := by
  decide +kernel
def t126176 : CertTree := (.conflictDup 2 4 7 10)
theorem t126176_ok : checkTreeNode 11 72 11 [1,7,6,9,0,0,4,10,2,3] [] [] t126176 = true := by
  decide +kernel
def t126175 : CertTree := (.conflictDup 0 3 5 7)
theorem t126175_ok : checkTreeNode 11 72 11 [1,7,6,9,0,10,4,0,2,3] [] [] t126175 = true := by
  decide +kernel
def t126174 : CertTree := (.branch false t162621 [(5,t162622),(7,t162623)])
theorem t126174_ok : checkTreeNode 11 72 11 [1,7,6,9,10,0,4,0,2,3] [] [] t126174 = true := by
  dsimp only [t126174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162621_ok,t162622_ok,t162623_ok]
  decide +kernel
def t126173 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126173_ok : checkTreeNode 11 72 11 [1,7,6,9,0,0,4,0,2,3] [10] [] t126173 = true := by
  decide +kernel
def t87182 : CertTree := (.conflictDup 3 5 7 10)
theorem t87182_ok : checkTreeNode 11 72 10 [1,0,0,6,8,7,4,9,2,3] [] [] t87182 = true := by
  decide +kernel
def t87181 : CertTree := (.conflictDup 2 4 4 6)
theorem t87181_ok : checkTreeNode 11 72 10 [1,0,9,6,8,7,4,0,2,3] [] [] t87181 = true := by
  decide +kernel
def t87180 : CertTree := (.advance 0 2 t126247)
theorem t87180_ok : checkTreeNode 11 72 10 [1,9,0,6,8,7,4,0,2,3] [] [] t87180 = true := by
  dsimp only [t87180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126247_ok]
  decide +kernel
def t87179 : CertTree := (.dual 10000 [(909,p 0x1529071483094147922082),(1818,p 0x38a1082),(455,p 0xa1082)] [])
theorem t87179_ok : checkTreeNode 11 72 10 [1,0,0,6,8,7,4,0,2,3] [9] [] t87179 = true := by
  decide +kernel
def t87178 : CertTree := (.conflictDup 2 4 7 10)
theorem t87178_ok : checkTreeNode 11 72 10 [1,0,8,6,0,7,4,9,2,3] [] [] t87178 = true := by
  decide +kernel
def t87177 : CertTree := (.branch false t126244 [(1,t126245),(7,t126246)])
theorem t87177_ok : checkTreeNode 11 72 10 [1,0,8,6,9,7,4,0,2,3] [] [] t87177 = true := by
  dsimp only [t87177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126244_ok,t126245_ok,t126246_ok]
  decide +kernel
def t87176 : CertTree := (.advance 0 2 t126243)
theorem t87176_ok : checkTreeNode 11 72 10 [1,9,8,6,0,7,4,0,2,3] [] [] t87176 = true := by
  dsimp only [t87176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126243_ok]
  decide +kernel
def t87175 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t87175_ok : checkTreeNode 11 72 10 [1,0,8,6,0,7,4,0,2,3] [9] [] t87175 = true := by
  decide +kernel
def t87174 : CertTree := (.branch false t126239 [(2,t126240),(4,t126241),(7,t126242)])
theorem t87174_ok : checkTreeNode 11 72 10 [1,8,0,6,0,7,4,0,2,3] [] [] t87174 = true := by
  dsimp only [t87174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126239_ok,t126240_ok,t126241_ok,t126242_ok]
  decide +kernel
def t87173 : CertTree := (.conflictDup 4 6 6 9)
theorem t87173_ok : checkTreeNode 11 72 10 [1,0,0,6,7,8,4,9,2,3] [] [] t87173 = true := by
  decide +kernel
def t87172 : CertTree := (.conflictDup 2 4 4 6)
theorem t87172_ok : checkTreeNode 11 72 10 [1,0,9,6,7,8,4,0,2,3] [] [] t87172 = true := by
  decide +kernel
def t87171 : CertTree := (.advance 0 2 t126238)
theorem t87171_ok : checkTreeNode 11 72 10 [1,9,0,6,7,8,4,0,2,3] [] [] t87171 = true := by
  dsimp only [t87171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126238_ok]
  decide +kernel
def t87170 : CertTree := (.dual 10000 [(909,p 0x1529071483094147922082),(1818,p 0x38a1082),(455,p 0xa1082)] [])
theorem t87170_ok : checkTreeNode 11 72 10 [1,0,0,6,7,8,4,0,2,3] [9] [] t87170 = true := by
  decide +kernel
def t87169 : CertTree := (.conflictDup 2 4 7 10)
theorem t87169_ok : checkTreeNode 11 72 10 [1,0,8,6,7,0,4,9,2,3] [] [] t87169 = true := by
  decide +kernel
def t87168 : CertTree := (.conflictDup 3 5 5 7)
theorem t87168_ok : checkTreeNode 11 72 10 [1,0,8,6,7,9,4,0,2,3] [] [] t87168 = true := by
  decide +kernel
def t87167 : CertTree := (.advance 0 2 t126237)
theorem t87167_ok : checkTreeNode 11 72 10 [1,9,8,6,7,0,4,0,2,3] [] [] t87167 = true := by
  dsimp only [t87167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126237_ok]
  decide +kernel
def t87166 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87166_ok : checkTreeNode 11 72 10 [1,0,8,6,7,0,4,0,2,3] [9] [] t87166 = true := by
  decide +kernel
def t87165 : CertTree := (.branch false t126233 [(2,t126234),(5,t126235),(7,t126236)])
theorem t87165_ok : checkTreeNode 11 72 10 [1,8,0,6,7,0,4,0,2,3] [] [] t87165 = true := by
  dsimp only [t87165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126233_ok,t126234_ok,t126235_ok,t126236_ok]
  decide +kernel
def t87164 : CertTree := (.conflictDup 2 4 6 8)
theorem t87164_ok : checkTreeNode 11 72 10 [1,0,7,6,0,8,4,9,2,3] [] [] t87164 = true := by
  decide +kernel
def t87163 : CertTree := (.branch false t126230 [(1,t126231),(7,t126232)])
theorem t87163_ok : checkTreeNode 11 72 10 [1,0,7,6,9,8,4,0,2,3] [] [] t87163 = true := by
  dsimp only [t87163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126230_ok,t126231_ok,t126232_ok]
  decide +kernel
def t87162 : CertTree := (.advance 0 2 t126229)
theorem t87162_ok : checkTreeNode 11 72 10 [1,9,7,6,0,8,4,0,2,3] [] [] t87162 = true := by
  dsimp only [t87162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126229_ok]
  decide +kernel
def t87161 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t87161_ok : checkTreeNode 11 72 10 [1,0,7,6,0,8,4,0,2,3] [9] [] t87161 = true := by
  decide +kernel
def t87160 : CertTree := (.conflictDup 3 5 7 10)
theorem t87160_ok : checkTreeNode 11 72 10 [1,0,7,6,8,0,4,9,2,3] [] [] t87160 = true := by
  decide +kernel
def t87159 : CertTree := (.conflictDup 2 4 5 7)
theorem t87159_ok : checkTreeNode 11 72 10 [1,0,7,6,8,9,4,0,2,3] [] [] t87159 = true := by
  decide +kernel
def t87158 : CertTree := (.advance 0 2 t126228)
theorem t87158_ok : checkTreeNode 11 72 10 [1,9,7,6,8,0,4,0,2,3] [] [] t87158 = true := by
  dsimp only [t87158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126228_ok]
  decide +kernel
def t87157 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87157_ok : checkTreeNode 11 72 10 [1,0,7,6,8,0,4,0,2,3] [9] [] t87157 = true := by
  decide +kernel
def t87156 : CertTree := (.branch false t126224 [(4,t126225),(5,t126226),(7,t126227)])
theorem t87156_ok : checkTreeNode 11 72 10 [1,8,7,6,0,0,4,0,2,3] [] [] t87156 = true := by
  dsimp only [t87156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126224_ok,t126225_ok,t126226_ok,t126227_ok]
  decide +kernel
def t87155 : CertTree := (.branch false t126220 [(2,t126221),(4,t126222),(5,t126223)])
theorem t87155_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,4,9,2,3] [] [] t87155 = true := by
  dsimp only [t87155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126220_ok,t126221_ok,t126222_ok,t126223_ok]
  decide +kernel
def t87154 : CertTree := (.branch false t126216 [(2,t126217),(4,t126218),(7,t126219)])
theorem t87154_ok : checkTreeNode 11 72 10 [1,7,0,6,0,9,4,0,2,3] [] [] t87154 = true := by
  dsimp only [t87154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126216_ok,t126217_ok,t126218_ok,t126219_ok]
  decide +kernel
def t87153 : CertTree := (.branch false t126212 [(2,t126213),(5,t126214),(7,t126215)])
theorem t87153_ok : checkTreeNode 11 72 10 [1,7,0,6,9,0,4,0,2,3] [] [] t87153 = true := by
  dsimp only [t87153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126212_ok,t126213_ok,t126214_ok,t126215_ok]
  decide +kernel
def t87152 : CertTree := (.branch false t126208 [(4,t126209),(5,t126210),(7,t126211)])
theorem t87152_ok : checkTreeNode 11 72 10 [1,7,9,6,0,0,4,0,2,3] [] [] t87152 = true := by
  dsimp only [t87152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126208_ok,t126209_ok,t126210_ok,t126211_ok]
  decide +kernel
def t87151 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t87151_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,4,0,2,3] [9] [] t87151 = true := by
  decide +kernel
def t87150 : CertTree := (.conflictDup 5 7 7 9)
theorem t87150_ok : checkTreeNode 11 72 10 [1,0,6,0,8,7,4,9,2,3] [] [] t87150 = true := by
  decide +kernel
def t87149 : CertTree := (.conflictDup 2 4 4 6)
theorem t87149_ok : checkTreeNode 11 72 10 [1,0,6,9,8,7,4,0,2,3] [] [] t87149 = true := by
  decide +kernel
def t87148 : CertTree := (.conflictDup 1 3 4 6)
theorem t87148_ok : checkTreeNode 11 72 10 [1,9,6,0,8,7,4,0,2,3] [] [] t87148 = true := by
  decide +kernel
def t87147 : CertTree := (.dual 9998 [(952,p 0x15290714830f1483122082),(238,p 0xa94838b10830e1882),(1667,p 0x10840a1082)] [])
theorem t87147_ok : checkTreeNode 11 72 10 [1,0,6,0,8,7,4,0,2,3] [9] [] t87147 = true := by
  decide +kernel
def t87146 : CertTree := (.conflictDup 2 4 7 10)
theorem t87146_ok : checkTreeNode 11 72 10 [1,0,6,8,0,7,4,9,2,3] [] [] t87146 = true := by
  decide +kernel
def t87145 : CertTree := (.branch false t126205 [(1,t126206),(7,t126207)])
theorem t87145_ok : checkTreeNode 11 72 10 [1,0,6,8,9,7,4,0,2,3] [] [] t87145 = true := by
  dsimp only [t87145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126205_ok,t126206_ok,t126207_ok]
  decide +kernel
def t87144 : CertTree := (.advance 0 2 t126204)
theorem t87144_ok : checkTreeNode 11 72 10 [1,9,6,8,0,7,4,0,2,3] [] [] t87144 = true := by
  dsimp only [t87144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126204_ok]
  decide +kernel
def t87143 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t87143_ok : checkTreeNode 11 72 10 [1,0,6,8,0,7,4,0,2,3] [9] [] t87143 = true := by
  decide +kernel
def t87142 : CertTree := (.branch false t126200 [(3,t126201),(4,t126202),(7,t126203)])
theorem t87142_ok : checkTreeNode 11 72 10 [1,8,6,0,0,7,4,0,2,3] [] [] t87142 = true := by
  dsimp only [t87142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126200_ok,t126201_ok,t126202_ok,t126203_ok]
  decide +kernel
def t87141 : CertTree := (.conflictDup 4 6 6 9)
theorem t87141_ok : checkTreeNode 11 72 10 [1,0,6,0,7,8,4,9,2,3] [] [] t87141 = true := by
  decide +kernel
def t87140 : CertTree := (.conflictDup 2 4 4 6)
theorem t87140_ok : checkTreeNode 11 72 10 [1,0,6,9,7,8,4,0,2,3] [] [] t87140 = true := by
  decide +kernel
def t87139 : CertTree := (.conflictDup 1 3 4 6)
theorem t87139_ok : checkTreeNode 11 72 10 [1,9,6,0,7,8,4,0,2,3] [] [] t87139 = true := by
  decide +kernel
def t87138 : CertTree := (.branch false t126196 [(1,t126197),(3,t126198),(7,t126199)])
theorem t87138_ok : checkTreeNode 11 72 10 [1,0,6,0,7,8,4,0,2,3] [9] [] t87138 = true := by
  dsimp only [t87138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126196_ok,t126197_ok,t126198_ok,t126199_ok]
  decide +kernel
def t87137 : CertTree := (.conflictDup 2 4 7 10)
theorem t87137_ok : checkTreeNode 11 72 10 [1,0,6,8,7,0,4,9,2,3] [] [] t87137 = true := by
  decide +kernel
def t87136 : CertTree := (.branch false t126193 [(1,t126194),(7,t126195)])
theorem t87136_ok : checkTreeNode 11 72 10 [1,0,6,8,7,9,4,0,2,3] [] [] t87136 = true := by
  dsimp only [t87136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126193_ok,t126194_ok,t126195_ok]
  decide +kernel
def t87135 : CertTree := (.conflictDup 1 3 3 5)
theorem t87135_ok : checkTreeNode 11 72 10 [1,9,6,8,7,0,4,0,2,3] [] [] t87135 = true := by
  decide +kernel
def t87134 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87134_ok : checkTreeNode 11 72 10 [1,0,6,8,7,0,4,0,2,3] [9] [] t87134 = true := by
  decide +kernel
def t87133 : CertTree := (.branch false t126189 [(3,t126190),(5,t126191),(7,t126192)])
theorem t87133_ok : checkTreeNode 11 72 10 [1,8,6,0,7,0,4,0,2,3] [] [] t87133 = true := by
  dsimp only [t87133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126189_ok,t126190_ok,t126191_ok,t126192_ok]
  decide +kernel
def t87132 : CertTree := (.conflictDup 2 4 6 8)
theorem t87132_ok : checkTreeNode 11 72 10 [1,0,6,7,0,8,4,9,2,3] [] [] t87132 = true := by
  decide +kernel
def t87131 : CertTree := (.branch false t126186 [(1,t126187),(7,t126188)])
theorem t87131_ok : checkTreeNode 11 72 10 [1,0,6,7,9,8,4,0,2,3] [] [] t87131 = true := by
  dsimp only [t87131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126186_ok,t126187_ok,t126188_ok]
  decide +kernel
def t87130 : CertTree := (.advance 0 2 t126185)
theorem t87130_ok : checkTreeNode 11 72 10 [1,9,6,7,0,8,4,0,2,3] [] [] t87130 = true := by
  dsimp only [t87130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126185_ok]
  decide +kernel
def t87129 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t87129_ok : checkTreeNode 11 72 10 [1,0,6,7,0,8,4,0,2,3] [9] [] t87129 = true := by
  decide +kernel
def t87128 : CertTree := (.conflictDup 3 5 6 9)
theorem t87128_ok : checkTreeNode 11 72 10 [1,0,6,7,8,0,4,9,2,3] [] [] t87128 = true := by
  decide +kernel
def t87127 : CertTree := (.conflictDup 2 4 5 7)
theorem t87127_ok : checkTreeNode 11 72 10 [1,0,6,7,8,9,4,0,2,3] [] [] t87127 = true := by
  decide +kernel
def t87126 : CertTree := (.conflictDup 1 3 3 5)
theorem t87126_ok : checkTreeNode 11 72 10 [1,9,6,7,8,0,4,0,2,3] [] [] t87126 = true := by
  decide +kernel
def t87125 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87125_ok : checkTreeNode 11 72 10 [1,0,6,7,8,0,4,0,2,3] [9] [] t87125 = true := by
  decide +kernel
def t87124 : CertTree := (.branch false t126181 [(4,t126182),(5,t126183),(7,t126184)])
theorem t87124_ok : checkTreeNode 11 72 10 [1,8,6,7,0,0,4,0,2,3] [] [] t87124 = true := by
  dsimp only [t87124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126181_ok,t126182_ok,t126183_ok,t126184_ok]
  decide +kernel
def t87123 : CertTree := (.conflictDup 0 3 7 10)
theorem t87123_ok : checkTreeNode 11 72 10 [1,7,6,0,0,0,4,9,2,3] [] [] t87123 = true := by
  decide +kernel
def t87122 : CertTree := (.conflictDup 1 3 5 7)
theorem t87122_ok : checkTreeNode 11 72 10 [1,7,6,0,0,9,4,0,2,3] [] [] t87122 = true := by
  decide +kernel
def t87121 : CertTree := (.branch false t126177 [(3,t126178),(5,t126179),(7,t126180)])
theorem t87121_ok : checkTreeNode 11 72 10 [1,7,6,0,9,0,4,0,2,3] [] [] t87121 = true := by
  dsimp only [t87121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126177_ok,t126178_ok,t126179_ok,t126180_ok]
  decide +kernel
def t87120 : CertTree := (.branch false t126173 [(4,t126174),(5,t126175),(7,t126176)])
theorem t87120_ok : checkTreeNode 11 72 10 [1,7,6,9,0,0,4,0,2,3] [] [] t87120 = true := by
  dsimp only [t87120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126173_ok,t126174_ok,t126175_ok,t126176_ok]
  decide +kernel
def t87119 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e58841842082102),(2857,p 0x6962108)] [])
theorem t87119_ok : checkTreeNode 11 72 10 [1,7,6,0,0,0,4,0,2,3] [9] [] t87119 = true := by
  decide +kernel
def t52333 : CertTree := (.dual 10000 [(909,p 0x3c62905922082),(909,p 0x3c629048e1882),(455,p 0xa1082)] [])
theorem t52333_ok : checkTreeNode 11 72 9 [1,0,0,6,0,7,4,8,2,3] [] [] t52333 = true := by
  decide +kernel
def t52332 : CertTree := (.branch false t87179 [(1,t87180),(2,t87181),(7,t87182)])
theorem t52332_ok : checkTreeNode 11 72 9 [1,0,0,6,8,7,4,0,2,3] [] [] t52332 = true := by
  dsimp only [t52332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87179_ok,t87180_ok,t87181_ok,t87182_ok]
  decide +kernel
def t52331 : CertTree := (.branch false t87175 [(1,t87176),(4,t87177),(7,t87178)])
theorem t52331_ok : checkTreeNode 11 72 9 [1,0,8,6,0,7,4,0,2,3] [] [] t52331 = true := by
  dsimp only [t52331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87175_ok,t87176_ok,t87177_ok,t87178_ok]
  decide +kernel
def t52330 : CertTree := (.advance 0 2 t87174)
theorem t52330_ok : checkTreeNode 11 72 9 [1,8,0,6,0,7,4,0,2,3] [] [] t52330 = true := by
  dsimp only [t52330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87174_ok]
  decide +kernel
def t52329 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t52329_ok : checkTreeNode 11 72 9 [1,0,0,6,0,7,4,0,2,3] [8] [] t52329 = true := by
  decide +kernel
def t52328 : CertTree := (.conflictDup 3 5 7 10)
theorem t52328_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,4,8,2,3] [] [] t52328 = true := by
  decide +kernel
def t52327 : CertTree := (.branch false t87170 [(1,t87171),(2,t87172),(7,t87173)])
theorem t52327_ok : checkTreeNode 11 72 9 [1,0,0,6,7,8,4,0,2,3] [] [] t52327 = true := by
  dsimp only [t52327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87170_ok,t87171_ok,t87172_ok,t87173_ok]
  decide +kernel
def t52326 : CertTree := (.branch false t87166 [(1,t87167),(5,t87168),(7,t87169)])
theorem t52326_ok : checkTreeNode 11 72 9 [1,0,8,6,7,0,4,0,2,3] [] [] t52326 = true := by
  dsimp only [t52326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87166_ok,t87167_ok,t87168_ok,t87169_ok]
  decide +kernel
def t52325 : CertTree := (.advance 0 2 t87165)
theorem t52325_ok : checkTreeNode 11 72 9 [1,8,0,6,7,0,4,0,2,3] [] [] t52325 = true := by
  dsimp only [t52325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87165_ok]
  decide +kernel
def t52324 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t52324_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,4,0,2,3] [8] [] t52324 = true := by
  decide +kernel
def t52323 : CertTree := (.conflictDup 2 4 7 10)
theorem t52323_ok : checkTreeNode 11 72 9 [1,0,7,6,0,0,4,8,2,3] [] [] t52323 = true := by
  decide +kernel
def t52322 : CertTree := (.branch false t87161 [(1,t87162),(4,t87163),(7,t87164)])
theorem t52322_ok : checkTreeNode 11 72 9 [1,0,7,6,0,8,4,0,2,3] [] [] t52322 = true := by
  dsimp only [t52322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87161_ok,t87162_ok,t87163_ok,t87164_ok]
  decide +kernel
def t52321 : CertTree := (.branch false t87157 [(1,t87158),(5,t87159),(7,t87160)])
theorem t52321_ok : checkTreeNode 11 72 9 [1,0,7,6,8,0,4,0,2,3] [] [] t52321 = true := by
  dsimp only [t52321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87157_ok,t87158_ok,t87159_ok,t87160_ok]
  decide +kernel
def t52320 : CertTree := (.advance 0 2 t87156)
theorem t52320_ok : checkTreeNode 11 72 9 [1,8,7,6,0,0,4,0,2,3] [] [] t52320 = true := by
  dsimp only [t52320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87156_ok]
  decide +kernel
def t52319 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t52319_ok : checkTreeNode 11 72 9 [1,0,7,6,0,0,4,0,2,3] [8] [] t52319 = true := by
  decide +kernel
def t52318 : CertTree := (.branch false t87151 [(2,t87152),(4,t87153),(5,t87154),(7,t87155)])
theorem t52318_ok : checkTreeNode 11 72 9 [1,7,0,6,0,0,4,0,2,3] [] [] t52318 = true := by
  dsimp only [t52318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87151_ok,t87152_ok,t87153_ok,t87154_ok,t87155_ok]
  decide +kernel
def t52317 : CertTree := (.dual 5000 [(347,p 0x44f1883122082),(139,p 0x3cd1483122082),(139,p 0xd10840e1882),(764,p 0xb10840a1082)] [])
theorem t52317_ok : checkTreeNode 11 72 9 [1,0,6,0,0,7,4,8,2,3] [] [] t52317 = true := by
  decide +kernel
def t52316 : CertTree := (.branch false t87147 [(1,t87148),(3,t87149),(7,t87150)])
theorem t52316_ok : checkTreeNode 11 72 9 [1,0,6,0,8,7,4,0,2,3] [] [] t52316 = true := by
  dsimp only [t52316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87147_ok,t87148_ok,t87149_ok,t87150_ok]
  decide +kernel
def t52315 : CertTree := (.branch false t87143 [(1,t87144),(4,t87145),(7,t87146)])
theorem t52315_ok : checkTreeNode 11 72 9 [1,0,6,8,0,7,4,0,2,3] [] [] t52315 = true := by
  dsimp only [t52315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87143_ok,t87144_ok,t87145_ok,t87146_ok]
  decide +kernel
def t52314 : CertTree := (.advance 0 2 t87142)
theorem t52314_ok : checkTreeNode 11 72 9 [1,8,6,0,0,7,4,0,2,3] [] [] t52314 = true := by
  dsimp only [t52314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87142_ok]
  decide +kernel
def t52313 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t52313_ok : checkTreeNode 11 72 9 [1,0,6,0,0,7,4,0,2,3] [8] [] t52313 = true := by
  decide +kernel
def t52312 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t52312_ok : checkTreeNode 11 72 9 [1,0,6,0,7,0,4,8,2,3] [] [] t52312 = true := by
  decide +kernel
def t52311 : CertTree := (.branch false t87138 [(1,t87139),(3,t87140),(7,t87141)])
theorem t52311_ok : checkTreeNode 11 72 9 [1,0,6,0,7,8,4,0,2,3] [] [] t52311 = true := by
  dsimp only [t52311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87138_ok,t87139_ok,t87140_ok,t87141_ok]
  decide +kernel
def t52310 : CertTree := (.branch false t87134 [(1,t87135),(5,t87136),(7,t87137)])
theorem t52310_ok : checkTreeNode 11 72 9 [1,0,6,8,7,0,4,0,2,3] [] [] t52310 = true := by
  dsimp only [t52310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87134_ok,t87135_ok,t87136_ok,t87137_ok]
  decide +kernel
def t52309 : CertTree := (.advance 0 2 t87133)
theorem t52309_ok : checkTreeNode 11 72 9 [1,8,6,0,7,0,4,0,2,3] [] [] t52309 = true := by
  dsimp only [t52309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87133_ok]
  decide +kernel
def t52308 : CertTree := (.dual 10000 [(333,p 0x54a41ca90628f1883162882),(1334,p 0x54941c78e628b14830e1882),(1000,p 0x318c10840a1082)] [])
theorem t52308_ok : checkTreeNode 11 72 9 [1,0,6,0,7,0,4,0,2,3] [8] [] t52308 = true := by
  decide +kernel
def t52307 : CertTree := (.conflictDup 2 4 7 10)
theorem t52307_ok : checkTreeNode 11 72 9 [1,0,6,7,0,0,4,8,2,3] [] [] t52307 = true := by
  decide +kernel
def t52306 : CertTree := (.branch false t87129 [(1,t87130),(4,t87131),(7,t87132)])
theorem t52306_ok : checkTreeNode 11 72 9 [1,0,6,7,0,8,4,0,2,3] [] [] t52306 = true := by
  dsimp only [t52306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87129_ok,t87130_ok,t87131_ok,t87132_ok]
  decide +kernel
def t52305 : CertTree := (.branch false t87125 [(1,t87126),(5,t87127),(7,t87128)])
theorem t52305_ok : checkTreeNode 11 72 9 [1,0,6,7,8,0,4,0,2,3] [] [] t52305 = true := by
  dsimp only [t52305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87125_ok,t87126_ok,t87127_ok,t87128_ok]
  decide +kernel
def t52304 : CertTree := (.advance 0 2 t87124)
theorem t52304_ok : checkTreeNode 11 72 9 [1,8,6,7,0,0,4,0,2,3] [] [] t52304 = true := by
  dsimp only [t52304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87124_ok]
  decide +kernel
def t52303 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t52303_ok : checkTreeNode 11 72 9 [1,0,6,7,0,0,4,0,2,3] [8] [] t52303 = true := by
  decide +kernel
def t52302 : CertTree := (.branch false t87119 [(3,t87120),(4,t87121),(5,t87122),(7,t87123)])
theorem t52302_ok : checkTreeNode 11 72 9 [1,7,6,0,0,0,4,0,2,3] [] [] t52302 = true := by
  dsimp only [t52302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87119_ok,t87120_ok,t87121_ok,t87122_ok,t87123_ok]
  decide +kernel
def t26815 : CertTree := (.dual 8 [(1,p 0xf34529048e1882),(1,p 0xf34529048a1082),(1,p 0xf2c529048a1082)] [])
theorem t26815_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,4,7,2,3] [] [] t26815 = true := by
  decide +kernel
def t26814 : CertTree := (.branch false t52329 [(1,t52330),(2,t52331),(4,t52332),(7,t52333)])
theorem t26814_ok : checkTreeNode 11 72 8 [1,0,0,6,0,7,4,0,2,3] [] [] t26814 = true := by
  dsimp only [t26814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52329_ok,t52330_ok,t52331_ok,t52332_ok,t52333_ok]
  decide +kernel
def t26813 : CertTree := (.branch false t52324 [(1,t52325),(2,t52326),(5,t52327),(7,t52328)])
theorem t26813_ok : checkTreeNode 11 72 8 [1,0,0,6,7,0,4,0,2,3] [] [] t26813 = true := by
  dsimp only [t26813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52324_ok,t52325_ok,t52326_ok,t52327_ok,t52328_ok]
  decide +kernel
def t26812 : CertTree := (.branch false t52319 [(1,t52320),(4,t52321),(5,t52322),(7,t52323)])
theorem t26812_ok : checkTreeNode 11 72 8 [1,0,7,6,0,0,4,0,2,3] [] [] t26812 = true := by
  dsimp only [t26812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52319_ok,t52320_ok,t52321_ok,t52322_ok,t52323_ok]
  decide +kernel
def t26811 : CertTree := (.advance 0 2 t52318)
theorem t26811_ok : checkTreeNode 11 72 8 [1,7,0,6,0,0,4,0,2,3] [] [] t26811 = true := by
  dsimp only [t26811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52318_ok]
  decide +kernel
def t26810 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t26810_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,4,0,2,3] [7] [] t26810 = true := by
  decide +kernel
def t26809 : CertTree := (.dual 8 [(1,p 0x1334b14830e1882),(1,p 0xf34b14830e1882)] [])
theorem t26809_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,4,7,2,3] [] [] t26809 = true := by
  decide +kernel
def t26808 : CertTree := (.branch false t52313 [(1,t52314),(3,t52315),(4,t52316),(7,t52317)])
theorem t26808_ok : checkTreeNode 11 72 8 [1,0,6,0,0,7,4,0,2,3] [] [] t26808 = true := by
  dsimp only [t26808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52313_ok,t52314_ok,t52315_ok,t52316_ok,t52317_ok]
  decide +kernel
def t26807 : CertTree := (.branch false t52308 [(1,t52309),(3,t52310),(5,t52311),(7,t52312)])
theorem t26807_ok : checkTreeNode 11 72 8 [1,0,6,0,7,0,4,0,2,3] [] [] t26807 = true := by
  dsimp only [t26807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52308_ok,t52309_ok,t52310_ok,t52311_ok,t52312_ok]
  decide +kernel
def t26806 : CertTree := (.branch false t52303 [(1,t52304),(4,t52305),(5,t52306),(7,t52307)])
theorem t26806_ok : checkTreeNode 11 72 8 [1,0,6,7,0,0,4,0,2,3] [] [] t26806 = true := by
  dsimp only [t26806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52303_ok,t52304_ok,t52305_ok,t52306_ok,t52307_ok]
  decide +kernel
def t26805 : CertTree := (.advance 0 2 t52302)
theorem t26805_ok : checkTreeNode 11 72 8 [1,7,6,0,0,0,4,0,2,3] [] [] t26805 = true := by
  dsimp only [t26805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52302_ok]
  decide +kernel
def t26804 : CertTree := (.dual 10002 [(1176,p 0xa9483913cd1483122082),(295,p 0xa94838f3cb10830e1882),(882,p 0x34b10840a1082)] [])
theorem t26804_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,4,0,2,3] [7] [] t26804 = true := by
  decide +kernel
def t11046 : CertTree := (.branch false t26810 [(1,t26811),(2,t26812),(4,t26813),(5,t26814),(7,t26815)])
theorem t11046_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,4,0,2,3] [] [] t11046 = true := by
  dsimp only [t11046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26810_ok,t26811_ok,t26812_ok,t26813_ok,t26814_ok,t26815_ok]
  decide +kernel
def t11045 : CertTree := (.branch false t26804 [(1,t26805),(3,t26806),(4,t26807),(5,t26808),(7,t26809)])
theorem t11045_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,4,0,2,3] [] [] t11045 = true := by
  dsimp only [t11045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26804_ok,t26805_ok,t26806_ok,t26807_ok,t26808_ok,t26809_ok]
  decide +kernel
end Pure11L72
