import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230564 : CertTree := (.conflictDup 1 4 6 8)
theorem t230564_ok : checkTreeNode 11 72 20 [1,10,6,8,13,2,19,5,4,3] [18] [] t230564 = true := by
  decide +kernel
def t230563 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230563_ok : checkTreeNode 11 72 20 [1,10,6,8,13,2,0,5,4,3] [19,18] [] t230563 = true := by
  decide +kernel
def t230390 : CertTree := (.conflictDup 2 5 6 9)
theorem t230390_ok : checkTreeNode 11 72 19 [1,10,6,8,13,2,18,5,4,3] [] [] t230390 = true := by
  decide +kernel
def t230389 : CertTree := (.branch false t230563 [(6,t230564)])
theorem t230389_ok : checkTreeNode 11 72 19 [1,10,6,8,13,2,0,5,4,3] [18] [] t230389 = true := by
  dsimp only [t230389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230563_ok,t230564_ok]
  decide +kernel
def t230388 : CertTree := (.conflictDup 3 6 7 10)
theorem t230388_ok : checkTreeNode 11 72 19 [1,9,5,12,11,2,6,18,4,3] [16] [] t230388 = true := by
  decide +kernel
def t230387 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230387_ok : checkTreeNode 11 72 19 [1,9,5,12,11,2,6,0,4,3] [18,16] [] t230387 = true := by
  decide +kernel
def t229927 : CertTree := (.branch false t230389 [(6,t230390)])
theorem t229927_ok : checkTreeNode 11 72 18 [1,10,6,8,13,2,0,5,4,3] [] [] t229927 = true := by
  dsimp only [t229927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230389_ok,t230390_ok]
  decide +kernel
def t229926 : CertTree := (.branch false t230387 [(7,t230388)])
theorem t229926_ok : checkTreeNode 11 72 18 [1,9,5,12,11,2,6,0,4,3] [16] [] t229926 = true := by
  dsimp only [t229926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230387_ok,t230388_ok]
  decide +kernel
def t228736 : CertTree := (.advance 0 3 t229927)
theorem t228736_ok : checkTreeNode 11 72 17 [1,10,6,8,13,2,0,5,4,3] [] [] t228736 = true := by
  dsimp only [t228736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229927_ok]
  decide +kernel
def t228735 : CertTree := (.conflictDup 3 5 7 10)
theorem t228735_ok : checkTreeNode 11 72 17 [1,9,5,12,11,2,6,16,4,3] [] [] t228735 = true := by
  decide +kernel
def t228734 : CertTree := (.advance 2 4 t229926)
theorem t228734_ok : checkTreeNode 11 72 17 [1,9,5,12,11,2,6,0,4,3] [16] [] t228734 = true := by
  dsimp only [t228734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229926_ok]
  decide +kernel
def t228733 : CertTree := (.conflictDup 2 5 7 10)
theorem t228733_ok : checkTreeNode 11 72 17 [1,9,5,12,6,2,11,16,4,3] [] [] t228733 = true := by
  decide +kernel
def t228732 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228732_ok : checkTreeNode 11 72 17 [1,9,5,12,6,2,11,0,4,3] [16] [] t228732 = true := by
  decide +kernel
def t228731 : CertTree := (.conflictDup 3 6 7 10)
theorem t228731_ok : checkTreeNode 11 72 17 [1,8,5,6,15,2,10,16,4,3] [] [] t228731 = true := by
  decide +kernel
def t228730 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t228730_ok : checkTreeNode 11 72 17 [1,8,5,6,15,2,10,0,4,3] [16] [] t228730 = true := by
  decide +kernel
def t226280 : CertTree := (.conflictDup 2 5 6 10)
theorem t226280_ok : checkTreeNode 11 72 16 [1,13,11,10,6,2,15,5,4,3] [] [] t226280 = true := by
  decide +kernel
def t226279 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226279_ok : checkTreeNode 11 72 16 [1,13,11,10,6,2,0,5,4,3] [15] [] t226279 = true := by
  decide +kernel
def t226278 : CertTree := (.conflictDup 2 5 6 10)
theorem t226278_ok : checkTreeNode 11 72 16 [1,13,10,11,6,2,15,5,4,3] [] [] t226278 = true := by
  decide +kernel
def t226277 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226277_ok : checkTreeNode 11 72 16 [1,13,10,11,6,2,0,5,4,3] [15] [] t226277 = true := by
  decide +kernel
def t226276 : CertTree := (.advance 1 3 t228736)
theorem t226276_ok : checkTreeNode 11 72 16 [1,10,6,8,13,2,0,5,4,3] [] [] t226276 = true := by
  dsimp only [t226276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228736_ok]
  decide +kernel
def t226275 : CertTree := (.branch false t228734 [(7,t228735)])
theorem t226275_ok : checkTreeNode 11 72 16 [1,9,5,12,11,2,6,0,4,3] [] [] t226275 = true := by
  dsimp only [t226275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228734_ok,t228735_ok]
  decide +kernel
def t226274 : CertTree := (.branch false t228732 [(7,t228733)])
theorem t226274_ok : checkTreeNode 11 72 16 [1,9,5,12,6,2,11,0,4,3] [] [] t226274 = true := by
  dsimp only [t226274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228732_ok,t228733_ok]
  decide +kernel
def t226273 : CertTree := (.conflictDup 1 4 7 9)
theorem t226273_ok : checkTreeNode 11 72 16 [1,8,5,6,0,2,10,15,4,3] [] [] t226273 = true := by
  decide +kernel
def t226272 : CertTree := (.branch false t228730 [(7,t228731)])
theorem t226272_ok : checkTreeNode 11 72 16 [1,8,5,6,15,2,10,0,4,3] [] [] t226272 = true := by
  dsimp only [t226272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228730_ok,t228731_ok]
  decide +kernel
def t226271 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t226271_ok : checkTreeNode 11 72 16 [1,8,5,6,0,2,10,0,4,3] [15] [] t226271 = true := by
  decide +kernel
def t221367 : CertTree := (.branch false t226279 [(6,t226280)])
theorem t221367_ok : checkTreeNode 11 72 15 [1,13,11,10,6,2,0,5,4,3] [] [] t221367 = true := by
  dsimp only [t221367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226279_ok,t226280_ok]
  decide +kernel
def t221366 : CertTree := (.branch false t226277 [(6,t226278)])
theorem t221366_ok : checkTreeNode 11 72 15 [1,13,10,11,6,2,0,5,4,3] [] [] t221366 = true := by
  dsimp only [t221366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226277_ok,t226278_ok]
  decide +kernel
def t221365 : CertTree := (.advance 4 6 t226276)
theorem t221365_ok : checkTreeNode 11 72 15 [1,10,6,8,13,2,0,5,4,3] [] [] t221365 = true := by
  dsimp only [t221365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226276_ok]
  decide +kernel
def t221364 : CertTree := (.conflictDup 1 3 7 10)
theorem t221364_ok : checkTreeNode 11 72 15 [1,9,12,5,11,2,6,14,4,3] [] [] t221364 = true := by
  decide +kernel
def t221363 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t221363_ok : checkTreeNode 11 72 15 [1,9,12,5,11,2,6,0,4,3] [14] [] t221363 = true := by
  decide +kernel
def t221362 : CertTree := (.conflictDup 5 7 7 9)
theorem t221362_ok : checkTreeNode 11 72 15 [1,9,0,5,6,2,14,12,4,3] [] [] t221362 = true := by
  decide +kernel
def t221361 : CertTree := (.conflictDup 2 4 7 10)
theorem t221361_ok : checkTreeNode 11 72 15 [1,9,14,5,6,2,0,12,4,3] [] [] t221361 = true := by
  decide +kernel
def t221360 : CertTree := (.dual 1 [] [])
theorem t221360_ok : checkTreeNode 11 72 15 [1,9,0,5,6,2,0,12,4,3] [14] [] t221360 = true := by
  decide +kernel
def t221359 : CertTree := (.conflictDup 1 3 7 10)
theorem t221359_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,0,14,4,3] [] [] t221359 = true := by
  decide +kernel
def t221358 : CertTree := (.conflictDup 0 3 4 7)
theorem t221358_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,14,0,4,3] [] [] t221358 = true := by
  decide +kernel
def t221357 : CertTree := (.dual 1 [] [])
theorem t221357_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,0,0,4,3] [14] [] t221357 = true := by
  decide +kernel
def t221356 : CertTree := (.advance 0 3 t226275)
theorem t221356_ok : checkTreeNode 11 72 15 [1,9,5,12,11,2,6,0,4,3] [] [] t221356 = true := by
  dsimp only [t221356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226275_ok]
  decide +kernel
def t221355 : CertTree := (.advance 0 3 t226274)
theorem t221355_ok : checkTreeNode 11 72 15 [1,9,5,12,6,2,11,0,4,3] [] [] t221355 = true := by
  dsimp only [t221355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226274_ok]
  decide +kernel
def t221354 : CertTree := (.branch false t226271 [(4,t226272),(7,t226273)])
theorem t221354_ok : checkTreeNode 11 72 15 [1,8,5,6,0,2,10,0,4,3] [] [] t221354 = true := by
  dsimp only [t221354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226271_ok,t226272_ok,t226273_ok]
  decide +kernel
def t210022 : CertTree := (.conflictDup 3 6 6 8)
theorem t210022_ok : checkTreeNode 11 72 14 [1,0,11,10,6,2,13,5,4,3] [] [] t210022 = true := by
  decide +kernel
def t210021 : CertTree := (.advance 0 2 t221367)
theorem t210021_ok : checkTreeNode 11 72 14 [1,13,11,10,6,2,0,5,4,3] [] [] t210021 = true := by
  dsimp only [t210021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221367_ok]
  decide +kernel
def t210020 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t210020_ok : checkTreeNode 11 72 14 [1,0,11,10,6,2,0,5,4,3] [13] [] t210020 = true := by
  decide +kernel
def t210019 : CertTree := (.conflictDup 2 5 5 10)
theorem t210019_ok : checkTreeNode 11 72 14 [1,0,10,11,6,2,13,5,4,3] [] [] t210019 = true := by
  decide +kernel
def t210018 : CertTree := (.advance 0 2 t221366)
theorem t210018_ok : checkTreeNode 11 72 14 [1,13,10,11,6,2,0,5,4,3] [] [] t210018 = true := by
  dsimp only [t210018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221366_ok]
  decide +kernel
def t210017 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t210017_ok : checkTreeNode 11 72 14 [1,0,10,11,6,2,0,5,4,3] [13] [] t210017 = true := by
  decide +kernel
def t210016 : CertTree := (.conflictDup 2 5 6 10)
theorem t210016_ok : checkTreeNode 11 72 14 [1,0,11,6,8,2,13,5,4,3] [] [] t210016 = true := by
  decide +kernel
def t210015 : CertTree := (.conflictDup 0 2 3 5)
theorem t210015_ok : checkTreeNode 11 72 14 [1,13,11,6,8,2,0,5,4,3] [] [] t210015 = true := by
  decide +kernel
def t210014 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210014_ok : checkTreeNode 11 72 14 [1,0,11,6,8,2,0,5,4,3] [13] [] t210014 = true := by
  decide +kernel
def t210013 : CertTree := (.conflictDup 0 4 6 10)
theorem t210013_ok : checkTreeNode 11 72 14 [1,10,8,6,0,2,13,5,4,3] [] [] t210013 = true := by
  decide +kernel
def t210012 : CertTree := (.conflictDup 0 3 3 5)
theorem t210012_ok : checkTreeNode 11 72 14 [1,10,8,6,13,2,0,5,4,3] [] [] t210012 = true := by
  decide +kernel
def t210011 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210011_ok : checkTreeNode 11 72 14 [1,10,8,6,0,2,0,5,4,3] [13] [] t210011 = true := by
  decide +kernel
def t210010 : CertTree := (.conflictDup 2 5 6 10)
theorem t210010_ok : checkTreeNode 11 72 14 [1,0,6,11,8,2,13,5,4,3] [] [] t210010 = true := by
  decide +kernel
def t210009 : CertTree := (.conflictDup 1 3 3 5)
theorem t210009_ok : checkTreeNode 11 72 14 [1,13,6,11,8,2,0,5,4,3] [] [] t210009 = true := by
  decide +kernel
def t210008 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t210008_ok : checkTreeNode 11 72 14 [1,0,6,11,8,2,0,5,4,3] [13] [] t210008 = true := by
  decide +kernel
def t210007 : CertTree := (.conflictDup 0 4 6 10)
theorem t210007_ok : checkTreeNode 11 72 14 [1,10,6,8,0,2,13,5,4,3] [] [] t210007 = true := by
  decide +kernel
def t210006 : CertTree := (.advance 2 4 t221365)
theorem t210006_ok : checkTreeNode 11 72 14 [1,10,6,8,13,2,0,5,4,3] [] [] t210006 = true := by
  dsimp only [t210006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221365_ok]
  decide +kernel
def t210005 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210005_ok : checkTreeNode 11 72 14 [1,10,6,8,0,2,0,5,4,3] [13] [] t210005 = true := by
  decide +kernel
def t210004 : CertTree := (.branch false t221363 [(7,t221364)])
theorem t210004_ok : checkTreeNode 11 72 14 [1,9,12,5,11,2,6,0,4,3] [] [] t210004 = true := by
  dsimp only [t210004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221363_ok,t221364_ok]
  decide +kernel
def t210003 : CertTree := (.branch false t221360 [(2,t221361),(6,t221362)])
theorem t210003_ok : checkTreeNode 11 72 14 [1,9,0,5,6,2,0,12,4,3] [] [] t210003 = true := by
  dsimp only [t210003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221360_ok,t221361_ok,t221362_ok]
  decide +kernel
def t210002 : CertTree := (.branch false t221357 [(6,t221358),(7,t221359)])
theorem t210002_ok : checkTreeNode 11 72 14 [1,9,12,5,6,2,0,0,4,3] [] [] t210002 = true := by
  dsimp only [t210002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221357_ok,t221358_ok,t221359_ok]
  decide +kernel
def t210001 : CertTree := (.conflictDup 0 4 7 10)
theorem t210001_ok : checkTreeNode 11 72 14 [1,8,6,5,0,2,10,13,4,3] [] [] t210001 = true := by
  decide +kernel
def t210000 : CertTree := (.conflictDup 0 3 4 6)
theorem t210000_ok : checkTreeNode 11 72 14 [1,8,6,5,13,2,10,0,4,3] [] [] t210000 = true := by
  decide +kernel
def t209999 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t209999_ok : checkTreeNode 11 72 14 [1,8,6,5,0,2,10,0,4,3] [13] [] t209999 = true := by
  decide +kernel
def t209998 : CertTree := (.advance 1 3 t221356)
theorem t209998_ok : checkTreeNode 11 72 14 [1,9,5,12,11,2,6,0,4,3] [] [] t209998 = true := by
  dsimp only [t209998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221356_ok]
  decide +kernel
def t209997 : CertTree := (.advance 1 3 t221355)
theorem t209997_ok : checkTreeNode 11 72 14 [1,9,5,12,6,2,11,0,4,3] [] [] t209997 = true := by
  dsimp only [t209997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221355_ok]
  decide +kernel
def t209996 : CertTree := (.advance 0 3 t221354)
theorem t209996_ok : checkTreeNode 11 72 14 [1,8,5,6,0,2,10,0,4,3] [] [] t209996 = true := by
  dsimp only [t209996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221354_ok]
  decide +kernel
def t187994 : CertTree := (.branch false t210020 [(1,t210021),(6,t210022)])
theorem t187994_ok : checkTreeNode 11 72 13 [1,0,11,10,6,2,0,5,4,3] [] [] t187994 = true := by
  dsimp only [t187994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210020_ok,t210021_ok,t210022_ok]
  decide +kernel
def t187993 : CertTree := (.branch false t210017 [(1,t210018),(6,t210019)])
theorem t187993_ok : checkTreeNode 11 72 13 [1,0,10,11,6,2,0,5,4,3] [] [] t187993 = true := by
  dsimp only [t187993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210017_ok,t210018_ok,t210019_ok]
  decide +kernel
def t187992 : CertTree := (.branch false t210014 [(1,t210015),(6,t210016)])
theorem t187992_ok : checkTreeNode 11 72 13 [1,0,11,6,8,2,0,5,4,3] [] [] t187992 = true := by
  dsimp only [t187992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210014_ok,t210015_ok,t210016_ok]
  decide +kernel
def t187991 : CertTree := (.branch false t210011 [(4,t210012),(6,t210013)])
theorem t187991_ok : checkTreeNode 11 72 13 [1,10,8,6,0,2,0,5,4,3] [] [] t187991 = true := by
  dsimp only [t187991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210011_ok,t210012_ok,t210013_ok]
  decide +kernel
def t187990 : CertTree := (.branch false t210008 [(1,t210009),(6,t210010)])
theorem t187990_ok : checkTreeNode 11 72 13 [1,0,6,11,8,2,0,5,4,3] [] [] t187990 = true := by
  dsimp only [t187990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210008_ok,t210009_ok,t210010_ok]
  decide +kernel
def t187989 : CertTree := (.branch false t210005 [(4,t210006),(6,t210007)])
theorem t187989_ok : checkTreeNode 11 72 13 [1,10,6,8,0,2,0,5,4,3] [] [] t187989 = true := by
  dsimp only [t187989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210005_ok,t210006_ok,t210007_ok]
  decide +kernel
def t187988 : CertTree := (.conflictDup 0 4 6 10)
theorem t187988_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,12,6,4,3] [] [] t187988 = true := by
  decide +kernel
def t187987 : CertTree := (.conflictDup 1 3 3 6)
theorem t187987_ok : checkTreeNode 11 72 13 [1,8,11,5,12,2,0,6,4,3] [] [] t187987 = true := by
  decide +kernel
def t187986 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t187986_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,0,6,4,3] [12] [] t187986 = true := by
  decide +kernel
def t187985 : CertTree := (.conflictDup 3 6 7 9)
theorem t187985_ok : checkTreeNode 11 72 13 [1,0,10,5,9,2,6,12,4,3] [] [] t187985 = true := by
  decide +kernel
def t187984 : CertTree := (.conflictDup 1 3 3 7)
theorem t187984_ok : checkTreeNode 11 72 13 [1,12,10,5,9,2,6,0,4,3] [] [] t187984 = true := by
  decide +kernel
def t187983 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187983_ok : checkTreeNode 11 72 13 [1,0,10,5,9,2,6,0,4,3] [12] [] t187983 = true := by
  decide +kernel
def t187982 : CertTree := (.conflictDup 1 3 7 10)
theorem t187982_ok : checkTreeNode 11 72 13 [1,10,9,5,0,2,6,12,4,3] [] [] t187982 = true := by
  decide +kernel
def t187981 : CertTree := (.conflictDup 0 3 4 7)
theorem t187981_ok : checkTreeNode 11 72 13 [1,10,9,5,12,2,6,0,4,3] [] [] t187981 = true := by
  decide +kernel
def t187980 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187980_ok : checkTreeNode 11 72 13 [1,10,9,5,0,2,6,0,4,3] [12] [] t187980 = true := by
  decide +kernel
def t187979 : CertTree := (.conflictDup 3 5 6 8)
theorem t187979_ok : checkTreeNode 11 72 13 [1,9,0,5,12,2,6,11,4,3] [] [] t187979 = true := by
  decide +kernel
def t187978 : CertTree := (.conflictDup 1 3 6 9)
theorem t187978_ok : checkTreeNode 11 72 13 [1,9,12,5,0,2,6,11,4,3] [] [] t187978 = true := by
  decide +kernel
def t187977 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187977_ok : checkTreeNode 11 72 13 [1,9,0,5,0,2,6,11,4,3] [12] [] t187977 = true := by
  decide +kernel
def t187976 : CertTree := (.conflictDup 4 7 7 10)
theorem t187976_ok : checkTreeNode 11 72 13 [1,9,0,5,11,2,6,12,4,3] [] [] t187976 = true := by
  decide +kernel
def t187975 : CertTree := (.advance 4 6 t210004)
theorem t187975_ok : checkTreeNode 11 72 13 [1,9,12,5,11,2,6,0,4,3] [] [] t187975 = true := by
  dsimp only [t187975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210004_ok]
  decide +kernel
def t187974 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t187974_ok : checkTreeNode 11 72 13 [1,9,0,5,11,2,6,0,4,3] [12] [] t187974 = true := by
  decide +kernel
def t187973 : CertTree := (.conflictDup 2 4 7 9)
theorem t187973_ok : checkTreeNode 11 72 13 [1,9,11,5,0,2,6,12,4,3] [] [] t187973 = true := by
  decide +kernel
def t187972 : CertTree := (.conflictDup 1 3 4 7)
theorem t187972_ok : checkTreeNode 11 72 13 [1,9,11,5,12,2,6,0,4,3] [] [] t187972 = true := by
  decide +kernel
def t187971 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t187971_ok : checkTreeNode 11 72 13 [1,9,11,5,0,2,6,0,4,3] [12] [] t187971 = true := by
  decide +kernel
def t187970 : CertTree := (.advance 3 6 t210003)
theorem t187970_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,0,12,4,3] [] [] t187970 = true := by
  dsimp only [t187970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210003_ok]
  decide +kernel
def t187969 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187969_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,12,0,4,3] [] [] t187969 = true := by
  decide +kernel
def t187968 : CertTree := (.advance 3 6 t210002)
theorem t187968_ok : checkTreeNode 11 72 13 [1,9,12,5,6,2,0,0,4,3] [] [] t187968 = true := by
  dsimp only [t187968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210002_ok]
  decide +kernel
def t187967 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t187967_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,0,0,4,3] [12] [] t187967 = true := by
  decide +kernel
def t187966 : CertTree := (.branch false t209999 [(4,t210000),(7,t210001)])
theorem t187966_ok : checkTreeNode 11 72 13 [1,8,6,5,0,2,10,0,4,3] [] [] t187966 = true := by
  dsimp only [t187966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209999_ok,t210000_ok,t210001_ok]
  decide +kernel
def t187965 : CertTree := (.conflictDup 3 5 7 10)
theorem t187965_ok : checkTreeNode 11 72 13 [1,0,5,10,9,2,6,12,4,3] [] [] t187965 = true := by
  decide +kernel
def t187964 : CertTree := (.conflictDup 1 3 4 7)
theorem t187964_ok : checkTreeNode 11 72 13 [1,12,5,10,9,2,6,0,4,3] [] [] t187964 = true := by
  decide +kernel
def t187963 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187963_ok : checkTreeNode 11 72 13 [1,0,5,10,9,2,6,0,4,3] [12] [] t187963 = true := by
  decide +kernel
def t187962 : CertTree := (.conflictDup 0 3 7 9)
theorem t187962_ok : checkTreeNode 11 72 13 [1,10,5,9,0,2,6,12,4,3] [] [] t187962 = true := by
  decide +kernel
def t187961 : CertTree := (.conflictDup 2 4 4 6)
theorem t187961_ok : checkTreeNode 11 72 13 [1,10,5,9,12,2,6,0,4,3] [] [] t187961 = true := by
  decide +kernel
def t187960 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187960_ok : checkTreeNode 11 72 13 [1,10,5,9,0,2,6,0,4,3] [12] [] t187960 = true := by
  decide +kernel
def t187959 : CertTree := (.conflictDup 4 7 7 10)
theorem t187959_ok : checkTreeNode 11 72 13 [1,9,5,0,11,2,6,12,4,3] [] [] t187959 = true := by
  decide +kernel
def t187958 : CertTree := (.advance 4 6 t209998)
theorem t187958_ok : checkTreeNode 11 72 13 [1,9,5,12,11,2,6,0,4,3] [] [] t187958 = true := by
  dsimp only [t187958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209998_ok]
  decide +kernel
def t187957 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t187957_ok : checkTreeNode 11 72 13 [1,9,5,0,11,2,6,0,4,3] [12] [] t187957 = true := by
  decide +kernel
def t187956 : CertTree := (.conflictDup 2 4 7 9)
theorem t187956_ok : checkTreeNode 11 72 13 [1,9,5,11,0,2,6,12,4,3] [] [] t187956 = true := by
  decide +kernel
def t187955 : CertTree := (.conflictDup 1 3 4 6)
theorem t187955_ok : checkTreeNode 11 72 13 [1,9,5,11,12,2,6,0,4,3] [] [] t187955 = true := by
  decide +kernel
def t187954 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187954_ok : checkTreeNode 11 72 13 [1,9,5,11,0,2,6,0,4,3] [12] [] t187954 = true := by
  decide +kernel
def t187953 : CertTree := (.conflictDup 3 5 7 9)
theorem t187953_ok : checkTreeNode 11 72 13 [1,0,5,10,6,2,9,12,4,3] [] [] t187953 = true := by
  decide +kernel
def t187952 : CertTree := (.conflictDup 1 3 4 7)
theorem t187952_ok : checkTreeNode 11 72 13 [1,12,5,10,6,2,9,0,4,3] [] [] t187952 = true := by
  decide +kernel
def t187951 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187951_ok : checkTreeNode 11 72 13 [1,0,5,10,6,2,9,0,4,3] [12] [] t187951 = true := by
  decide +kernel
def t187950 : CertTree := (.conflictDup 4 7 7 10)
theorem t187950_ok : checkTreeNode 11 72 13 [1,9,5,0,6,2,11,12,4,3] [] [] t187950 = true := by
  decide +kernel
def t187949 : CertTree := (.advance 5 7 t209997)
theorem t187949_ok : checkTreeNode 11 72 13 [1,9,5,12,6,2,11,0,4,3] [] [] t187949 = true := by
  dsimp only [t187949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209997_ok]
  decide +kernel
def t187948 : CertTree := (.dual 10000 [(3333,p 0xa4202908),(3334,p 0x2108)] [])
theorem t187948_ok : checkTreeNode 11 72 13 [1,9,5,0,6,2,11,0,4,3] [12] [] t187948 = true := by
  decide +kernel
def t187947 : CertTree := (.conflictDup 3 6 7 10)
theorem t187947_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,0,12,4,3] [] [] t187947 = true := by
  decide +kernel
def t187946 : CertTree := (.conflictDup 1 3 5 7)
theorem t187946_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,12,0,4,3] [] [] t187946 = true := by
  decide +kernel
def t187945 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t187945_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,0,0,4,3] [12] [] t187945 = true := by
  decide +kernel
def t187944 : CertTree := (.advance 1 3 t209996)
theorem t187944_ok : checkTreeNode 11 72 13 [1,8,5,6,0,2,10,0,4,3] [] [] t187944 = true := by
  dsimp only [t187944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209996_ok]
  decide +kernel
def t157165 : CertTree := (.conflictDup 3 5 6 8)
theorem t157165_ok : checkTreeNode 11 72 12 [1,0,0,10,6,2,11,5,4,3] [] [] t157165 = true := by
  decide +kernel
def t157164 : CertTree := (.advance 7 10 t187994)
theorem t157164_ok : checkTreeNode 11 72 12 [1,0,11,10,6,2,0,5,4,3] [] [] t157164 = true := by
  dsimp only [t157164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187994_ok]
  decide +kernel
def t157163 : CertTree := (.conflictDup 0 2 7 10)
theorem t157163_ok : checkTreeNode 11 72 12 [1,11,0,10,6,2,0,5,4,3] [] [] t157163 = true := by
  decide +kernel
def t157162 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t157162_ok : checkTreeNode 11 72 12 [1,0,0,10,6,2,0,5,4,3] [11] [] t157162 = true := by
  decide +kernel
def t157161 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t157161_ok : checkTreeNode 11 72 12 [1,0,10,0,6,2,11,5,4,3] [] [] t157161 = true := by
  decide +kernel
def t157160 : CertTree := (.advance 7 10 t187993)
theorem t157160_ok : checkTreeNode 11 72 12 [1,0,10,11,6,2,0,5,4,3] [] [] t157160 = true := by
  dsimp only [t157160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187993_ok]
  decide +kernel
def t157159 : CertTree := (.conflictDup 0 2 7 10)
theorem t157159_ok : checkTreeNode 11 72 12 [1,11,10,0,6,2,0,5,4,3] [] [] t157159 = true := by
  decide +kernel
def t157158 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t157158_ok : checkTreeNode 11 72 12 [1,0,10,0,6,2,0,5,4,3] [11] [] t157158 = true := by
  decide +kernel
def t157157 : CertTree := (.conflictDup 3 6 6 8)
theorem t157157_ok : checkTreeNode 11 72 12 [1,0,0,6,8,2,11,5,4,3] [] [] t157157 = true := by
  decide +kernel
def t157156 : CertTree := (.advance 7 10 t187992)
theorem t157156_ok : checkTreeNode 11 72 12 [1,0,11,6,8,2,0,5,4,3] [] [] t157156 = true := by
  dsimp only [t157156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187992_ok]
  decide +kernel
def t157155 : CertTree := (.conflictDup 0 2 7 10)
theorem t157155_ok : checkTreeNode 11 72 12 [1,11,0,6,8,2,0,5,4,3] [] [] t157155 = true := by
  decide +kernel
def t157154 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t157154_ok : checkTreeNode 11 72 12 [1,0,0,6,8,2,0,5,4,3] [11] [] t157154 = true := by
  decide +kernel
def t157153 : CertTree := (.advance 7 10 t187991)
theorem t157153_ok : checkTreeNode 11 72 12 [1,10,8,6,0,2,0,5,4,3] [] [] t157153 = true := by
  dsimp only [t157153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187991_ok]
  decide +kernel
def t157152 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t157152_ok : checkTreeNode 11 72 12 [1,0,6,0,8,2,11,5,4,3] [] [] t157152 = true := by
  decide +kernel
def t157151 : CertTree := (.advance 7 10 t187990)
theorem t157151_ok : checkTreeNode 11 72 12 [1,0,6,11,8,2,0,5,4,3] [] [] t157151 = true := by
  dsimp only [t157151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187990_ok]
  decide +kernel
def t157150 : CertTree := (.conflictDup 0 2 7 10)
theorem t157150_ok : checkTreeNode 11 72 12 [1,11,6,0,8,2,0,5,4,3] [] [] t157150 = true := by
  decide +kernel
def t157149 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t157149_ok : checkTreeNode 11 72 12 [1,0,6,0,8,2,0,5,4,3] [11] [] t157149 = true := by
  decide +kernel
def t157148 : CertTree := (.advance 7 10 t187989)
theorem t157148_ok : checkTreeNode 11 72 12 [1,10,6,8,0,2,0,5,4,3] [] [] t157148 = true := by
  dsimp only [t157148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187989_ok]
  decide +kernel
def t157147 : CertTree := (.conflictDup 5 7 7 10)
theorem t157147_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,11,6,4,3] [] [] t157147 = true := by
  decide +kernel
def t157146 : CertTree := (.conflictDup 4 6 7 10)
theorem t157146_ok : checkTreeNode 11 72 12 [1,8,0,5,11,2,0,6,4,3] [] [] t157146 = true := by
  decide +kernel
def t157145 : CertTree := (.branch false t187986 [(4,t187987),(6,t187988)])
theorem t157145_ok : checkTreeNode 11 72 12 [1,8,11,5,0,2,0,6,4,3] [] [] t157145 = true := by
  dsimp only [t157145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187986_ok,t187987_ok,t187988_ok]
  decide +kernel
def t157144 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t157144_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,0,6,4,3] [11] [] t157144 = true := by
  decide +kernel
def t157143 : CertTree := (.branch false t187983 [(1,t187984),(7,t187985)])
theorem t157143_ok : checkTreeNode 11 72 12 [1,0,10,5,9,2,6,0,4,3] [] [] t157143 = true := by
  dsimp only [t157143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187983_ok,t187984_ok,t187985_ok]
  decide +kernel
def t157142 : CertTree := (.conflictDup 4 7 7 10)
theorem t157142_ok : checkTreeNode 11 72 12 [1,0,9,5,10,2,6,11,4,3] [] [] t157142 = true := by
  decide +kernel
def t157141 : CertTree := (.conflictDup 0 2 4 6)
theorem t157141_ok : checkTreeNode 11 72 12 [1,11,9,5,10,2,6,0,4,3] [] [] t157141 = true := by
  decide +kernel
def t157140 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157140_ok : checkTreeNode 11 72 12 [1,0,9,5,10,2,6,0,4,3] [11] [] t157140 = true := by
  decide +kernel
def t157139 : CertTree := (.branch false t187980 [(4,t187981),(7,t187982)])
theorem t157139_ok : checkTreeNode 11 72 12 [1,10,9,5,0,2,6,0,4,3] [] [] t157139 = true := by
  dsimp only [t157139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187980_ok,t187981_ok,t187982_ok]
  decide +kernel
def t157138 : CertTree := (.branch false t187977 [(2,t187978),(4,t187979)])
theorem t157138_ok : checkTreeNode 11 72 12 [1,9,0,5,0,2,6,11,4,3] [] [] t157138 = true := by
  dsimp only [t157138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187977_ok,t187978_ok,t187979_ok]
  decide +kernel
def t157137 : CertTree := (.branch false t187974 [(2,t187975),(7,t187976)])
theorem t157137_ok : checkTreeNode 11 72 12 [1,9,0,5,11,2,6,0,4,3] [] [] t157137 = true := by
  dsimp only [t157137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187974_ok,t187975_ok,t187976_ok]
  decide +kernel
def t157136 : CertTree := (.branch false t187971 [(4,t187972),(7,t187973)])
theorem t157136_ok : checkTreeNode 11 72 12 [1,9,11,5,0,2,6,0,4,3] [] [] t157136 = true := by
  dsimp only [t157136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187971_ok,t187972_ok,t187973_ok]
  decide +kernel
def t157135 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157135_ok : checkTreeNode 11 72 12 [1,9,0,5,0,2,6,0,4,3] [11] [] t157135 = true := by
  decide +kernel
def t157134 : CertTree := (.branch false t187967 [(2,t187968),(6,t187969),(7,t187970)])
theorem t157134_ok : checkTreeNode 11 72 12 [1,9,0,5,6,2,0,0,4,3] [] [] t157134 = true := by
  dsimp only [t157134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187967_ok,t187968_ok,t187969_ok,t187970_ok]
  decide +kernel
def t157133 : CertTree := (.advance 5 7 t187966)
theorem t157133_ok : checkTreeNode 11 72 12 [1,8,6,5,0,2,10,0,4,3] [] [] t157133 = true := by
  dsimp only [t157133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187966_ok]
  decide +kernel
def t157132 : CertTree := (.branch false t187963 [(1,t187964),(7,t187965)])
theorem t157132_ok : checkTreeNode 11 72 12 [1,0,5,10,9,2,6,0,4,3] [] [] t157132 = true := by
  dsimp only [t157132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187963_ok,t187964_ok,t187965_ok]
  decide +kernel
def t157131 : CertTree := (.conflictDup 4 7 7 10)
theorem t157131_ok : checkTreeNode 11 72 12 [1,0,5,9,10,2,6,11,4,3] [] [] t157131 = true := by
  decide +kernel
def t157130 : CertTree := (.conflictDup 0 2 4 6)
theorem t157130_ok : checkTreeNode 11 72 12 [1,11,5,9,10,2,6,0,4,3] [] [] t157130 = true := by
  decide +kernel
def t157129 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157129_ok : checkTreeNode 11 72 12 [1,0,5,9,10,2,6,0,4,3] [11] [] t157129 = true := by
  decide +kernel
def t157128 : CertTree := (.branch false t187960 [(4,t187961),(7,t187962)])
theorem t157128_ok : checkTreeNode 11 72 12 [1,10,5,9,0,2,6,0,4,3] [] [] t157128 = true := by
  dsimp only [t157128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187960_ok,t187961_ok,t187962_ok]
  decide +kernel
def t157127 : CertTree := (.conflictDup 0 3 7 9)
theorem t157127_ok : checkTreeNode 11 72 12 [1,9,5,0,0,2,6,11,4,3] [] [] t157127 = true := by
  decide +kernel
def t157126 : CertTree := (.branch false t187957 [(3,t187958),(7,t187959)])
theorem t157126_ok : checkTreeNode 11 72 12 [1,9,5,0,11,2,6,0,4,3] [] [] t157126 = true := by
  dsimp only [t157126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187957_ok,t187958_ok,t187959_ok]
  decide +kernel
def t157125 : CertTree := (.branch false t187954 [(4,t187955),(7,t187956)])
theorem t157125_ok : checkTreeNode 11 72 12 [1,9,5,11,0,2,6,0,4,3] [] [] t157125 = true := by
  dsimp only [t157125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187954_ok,t187955_ok,t187956_ok]
  decide +kernel
def t157124 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157124_ok : checkTreeNode 11 72 12 [1,9,5,0,0,2,6,0,4,3] [11] [] t157124 = true := by
  decide +kernel
def t157123 : CertTree := (.conflictDup 2 4 7 10)
theorem t157123_ok : checkTreeNode 11 72 12 [1,0,5,11,6,2,10,9,4,3] [] [] t157123 = true := by
  decide +kernel
def t157122 : CertTree := (.conflictDup 1 3 7 10)
theorem t157122_ok : checkTreeNode 11 72 12 [1,11,5,0,6,2,10,9,4,3] [] [] t157122 = true := by
  decide +kernel
def t157121 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t157121_ok : checkTreeNode 11 72 12 [1,0,5,0,6,2,10,9,4,3] [11] [] t157121 = true := by
  decide +kernel
def t157120 : CertTree := (.branch false t187951 [(1,t187952),(7,t187953)])
theorem t157120_ok : checkTreeNode 11 72 12 [1,0,5,10,6,2,9,0,4,3] [] [] t157120 = true := by
  dsimp only [t157120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187951_ok,t187952_ok,t187953_ok]
  decide +kernel
def t157119 : CertTree := (.conflictDup 4 7 7 10)
theorem t157119_ok : checkTreeNode 11 72 12 [1,0,5,9,6,2,10,11,4,3] [] [] t157119 = true := by
  decide +kernel
def t157118 : CertTree := (.conflictDup 0 2 5 7)
theorem t157118_ok : checkTreeNode 11 72 12 [1,11,5,9,6,2,10,0,4,3] [] [] t157118 = true := by
  decide +kernel
def t157117 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157117_ok : checkTreeNode 11 72 12 [1,0,5,9,6,2,10,0,4,3] [11] [] t157117 = true := by
  decide +kernel
def t157116 : CertTree := (.conflictDup 0 3 7 9)
theorem t157116_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,0,11,4,3] [] [] t157116 = true := by
  decide +kernel
def t157115 : CertTree := (.branch false t187948 [(3,t187949),(7,t187950)])
theorem t157115_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,11,0,4,3] [] [] t157115 = true := by
  dsimp only [t157115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187948_ok,t187949_ok,t187950_ok]
  decide +kernel
def t157114 : CertTree := (.branch false t187945 [(6,t187946),(7,t187947)])
theorem t157114_ok : checkTreeNode 11 72 12 [1,9,5,11,6,2,0,0,4,3] [] [] t157114 = true := by
  dsimp only [t157114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187945_ok,t187946_ok,t187947_ok]
  decide +kernel
def t157113 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t157113_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,0,0,4,3] [11] [] t157113 = true := by
  decide +kernel
def t157112 : CertTree := (.advance 5 7 t187944)
theorem t157112_ok : checkTreeNode 11 72 12 [1,8,5,6,0,2,10,0,4,3] [] [] t157112 = true := by
  dsimp only [t157112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187944_ok]
  decide +kernel
def t120121 : CertTree := (.conflictDup 5 7 7 10)
theorem t120121_ok : checkTreeNode 11 72 11 [1,0,0,0,6,2,10,5,4,3] [] [] t120121 = true := by
  decide +kernel
def t120120 : CertTree := (.branch false t157162 [(1,t157163),(2,t157164),(6,t157165)])
theorem t120120_ok : checkTreeNode 11 72 11 [1,0,0,10,6,2,0,5,4,3] [] [] t120120 = true := by
  dsimp only [t120120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157162_ok,t157163_ok,t157164_ok,t157165_ok]
  decide +kernel
def t120119 : CertTree := (.branch false t157158 [(1,t157159),(3,t157160),(6,t157161)])
theorem t120119_ok : checkTreeNode 11 72 11 [1,0,10,0,6,2,0,5,4,3] [] [] t120119 = true := by
  dsimp only [t120119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157158_ok,t157159_ok,t157160_ok,t157161_ok]
  decide +kernel
def t120118 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t120118_ok : checkTreeNode 11 72 11 [1,10,0,0,6,2,0,5,4,3] [] [] t120118 = true := by
  decide +kernel
def t120117 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t120117_ok : checkTreeNode 11 72 11 [1,0,0,0,6,2,0,5,4,3] [10] [] t120117 = true := by
  decide +kernel
def t120116 : CertTree := (.branch false t157154 [(1,t157155),(2,t157156),(6,t157157)])
theorem t120116_ok : checkTreeNode 11 72 11 [1,0,0,6,8,2,0,5,4,3] [] [] t120116 = true := by
  dsimp only [t120116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157154_ok,t157155_ok,t157156_ok,t157157_ok]
  decide +kernel
def t120115 : CertTree := (.conflictDup 5 7 7 10)
theorem t120115_ok : checkTreeNode 11 72 11 [1,0,8,6,0,2,10,5,4,3] [] [] t120115 = true := by
  decide +kernel
def t120114 : CertTree := (.conflictDup 4 6 7 10)
theorem t120114_ok : checkTreeNode 11 72 11 [1,0,8,6,10,2,0,5,4,3] [] [] t120114 = true := by
  decide +kernel
def t120113 : CertTree := (.advance 0 2 t157153)
theorem t120113_ok : checkTreeNode 11 72 11 [1,10,8,6,0,2,0,5,4,3] [] [] t120113 = true := by
  dsimp only [t120113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157153_ok]
  decide +kernel
def t120112 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t120112_ok : checkTreeNode 11 72 11 [1,0,8,6,0,2,0,5,4,3] [10] [] t120112 = true := by
  decide +kernel
def t120111 : CertTree := (.branch false t157149 [(1,t157150),(3,t157151),(6,t157152)])
theorem t120111_ok : checkTreeNode 11 72 11 [1,0,6,0,8,2,0,5,4,3] [] [] t120111 = true := by
  dsimp only [t120111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157149_ok,t157150_ok,t157151_ok,t157152_ok]
  decide +kernel
def t120110 : CertTree := (.conflictDup 5 7 7 10)
theorem t120110_ok : checkTreeNode 11 72 11 [1,0,6,8,0,2,10,5,4,3] [] [] t120110 = true := by
  decide +kernel
def t120109 : CertTree := (.conflictDup 4 6 7 10)
theorem t120109_ok : checkTreeNode 11 72 11 [1,0,6,8,10,2,0,5,4,3] [] [] t120109 = true := by
  decide +kernel
def t120108 : CertTree := (.advance 0 2 t157148)
theorem t120108_ok : checkTreeNode 11 72 11 [1,10,6,8,0,2,0,5,4,3] [] [] t120108 = true := by
  dsimp only [t120108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157148_ok]
  decide +kernel
def t120107 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t120107_ok : checkTreeNode 11 72 11 [1,0,6,8,0,2,0,5,4,3] [10] [] t120107 = true := by
  decide +kernel
def t120106 : CertTree := (.branch false t157144 [(2,t157145),(4,t157146),(6,t157147)])
theorem t120106_ok : checkTreeNode 11 72 11 [1,8,0,5,0,2,0,6,4,3] [] [] t120106 = true := by
  dsimp only [t120106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157144_ok,t157145_ok,t157146_ok,t157147_ok]
  decide +kernel
def t120105 : CertTree := (.conflictDup 4 7 7 10)
theorem t120105_ok : checkTreeNode 11 72 11 [1,0,0,5,9,2,6,10,4,3] [] [] t120105 = true := by
  decide +kernel
def t120104 : CertTree := (.advance 4 6 t157143)
theorem t120104_ok : checkTreeNode 11 72 11 [1,0,10,5,9,2,6,0,4,3] [] [] t120104 = true := by
  dsimp only [t120104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157143_ok]
  decide +kernel
def t120103 : CertTree := (.conflictDup 0 2 4 6)
theorem t120103_ok : checkTreeNode 11 72 11 [1,10,0,5,9,2,6,0,4,3] [] [] t120103 = true := by
  decide +kernel
def t120102 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t120102_ok : checkTreeNode 11 72 11 [1,0,0,5,9,2,6,0,4,3] [10] [] t120102 = true := by
  decide +kernel
def t120101 : CertTree := (.conflictDup 2 4 7 9)
theorem t120101_ok : checkTreeNode 11 72 11 [1,0,9,5,0,2,6,10,4,3] [] [] t120101 = true := by
  decide +kernel
def t120100 : CertTree := (.branch false t157140 [(1,t157141),(7,t157142)])
theorem t120100_ok : checkTreeNode 11 72 11 [1,0,9,5,10,2,6,0,4,3] [] [] t120100 = true := by
  dsimp only [t120100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157140_ok,t157141_ok,t157142_ok]
  decide +kernel
def t120099 : CertTree := (.advance 0 2 t157139)
theorem t120099_ok : checkTreeNode 11 72 11 [1,10,9,5,0,2,6,0,4,3] [] [] t120099 = true := by
  dsimp only [t120099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157139_ok]
  decide +kernel
def t120098 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t120098_ok : checkTreeNode 11 72 11 [1,0,9,5,0,2,6,0,4,3] [10] [] t120098 = true := by
  decide +kernel
def t120097 : CertTree := (.branch false t157135 [(2,t157136),(4,t157137),(7,t157138)])
theorem t120097_ok : checkTreeNode 11 72 11 [1,9,0,5,0,2,6,0,4,3] [] [] t120097 = true := by
  dsimp only [t120097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157135_ok,t157136_ok,t157137_ok,t157138_ok]
  decide +kernel
def t120096 : CertTree := (.conflictDup 2 4 7 9)
theorem t120096_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,0,10,4,3] [] [] t120096 = true := by
  decide +kernel
def t120095 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t120095_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,10,0,4,3] [] [] t120095 = true := by
  decide +kernel
def t120094 : CertTree := (.conflictDup 0 2 3 5)
theorem t120094_ok : checkTreeNode 11 72 11 [1,10,9,5,6,2,0,0,4,3] [] [] t120094 = true := by
  decide +kernel
def t120093 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t120093_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,0,0,4,3] [10] [] t120093 = true := by
  decide +kernel
def t120092 : CertTree := (.advance 3 5 t157134)
theorem t120092_ok : checkTreeNode 11 72 11 [1,9,0,5,6,2,0,0,4,3] [] [] t120092 = true := by
  dsimp only [t120092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157134_ok]
  decide +kernel
def t120091 : CertTree := (.conflictDup 1 3 7 9)
theorem t120091_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,0,10,4,3] [] [] t120091 = true := by
  decide +kernel
def t120090 : CertTree := (.advance 2 4 t157133)
theorem t120090_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,10,0,4,3] [] [] t120090 = true := by
  dsimp only [t120090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157133_ok]
  decide +kernel
def t120089 : CertTree := (.conflictDup 0 3 3 5)
theorem t120089_ok : checkTreeNode 11 72 11 [1,8,6,5,10,2,0,0,4,3] [] [] t120089 = true := by
  decide +kernel
def t120088 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t120088_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,0,0,4,3] [10] [] t120088 = true := by
  decide +kernel
def t120087 : CertTree := (.conflictDup 4 7 7 10)
theorem t120087_ok : checkTreeNode 11 72 11 [1,0,5,0,9,2,6,10,4,3] [] [] t120087 = true := by
  decide +kernel
def t120086 : CertTree := (.advance 4 6 t157132)
theorem t120086_ok : checkTreeNode 11 72 11 [1,0,5,10,9,2,6,0,4,3] [] [] t120086 = true := by
  dsimp only [t120086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157132_ok]
  decide +kernel
def t120085 : CertTree := (.conflictDup 0 2 4 6)
theorem t120085_ok : checkTreeNode 11 72 11 [1,10,5,0,9,2,6,0,4,3] [] [] t120085 = true := by
  decide +kernel
def t120084 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t120084_ok : checkTreeNode 11 72 11 [1,0,5,0,9,2,6,0,4,3] [10] [] t120084 = true := by
  decide +kernel
def t120083 : CertTree := (.conflictDup 2 4 7 9)
theorem t120083_ok : checkTreeNode 11 72 11 [1,0,5,9,0,2,6,10,4,3] [] [] t120083 = true := by
  decide +kernel
def t120082 : CertTree := (.branch false t157129 [(1,t157130),(7,t157131)])
theorem t120082_ok : checkTreeNode 11 72 11 [1,0,5,9,10,2,6,0,4,3] [] [] t120082 = true := by
  dsimp only [t120082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157129_ok,t157130_ok,t157131_ok]
  decide +kernel
def t120081 : CertTree := (.advance 0 2 t157128)
theorem t120081_ok : checkTreeNode 11 72 11 [1,10,5,9,0,2,6,0,4,3] [] [] t120081 = true := by
  dsimp only [t120081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157128_ok]
  decide +kernel
def t120080 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t120080_ok : checkTreeNode 11 72 11 [1,0,5,9,0,2,6,0,4,3] [10] [] t120080 = true := by
  decide +kernel
def t120079 : CertTree := (.branch false t157124 [(3,t157125),(4,t157126),(7,t157127)])
theorem t120079_ok : checkTreeNode 11 72 11 [1,9,5,0,0,2,6,0,4,3] [] [] t120079 = true := by
  dsimp only [t120079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157124_ok,t157125_ok,t157126_ok,t157127_ok]
  decide +kernel
def t120078 : CertTree := (.branch false t157121 [(1,t157122),(3,t157123)])
theorem t120078_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,10,9,4,3] [] [] t120078 = true := by
  dsimp only [t120078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157121_ok,t157122_ok,t157123_ok]
  decide +kernel
def t120077 : CertTree := (.conflictDup 3 5 7 10)
theorem t120077_ok : checkTreeNode 11 72 11 [1,0,5,10,6,2,0,9,4,3] [] [] t120077 = true := by
  decide +kernel
def t120076 : CertTree := (.conflictDup 0 3 7 10)
theorem t120076_ok : checkTreeNode 11 72 11 [1,10,5,0,6,2,0,9,4,3] [] [] t120076 = true := by
  decide +kernel
def t120075 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t120075_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,0,9,4,3] [10] [] t120075 = true := by
  decide +kernel
def t120074 : CertTree := (.conflictDup 4 7 7 10)
theorem t120074_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,9,10,4,3] [] [] t120074 = true := by
  decide +kernel
def t120073 : CertTree := (.advance 5 7 t157120)
theorem t120073_ok : checkTreeNode 11 72 11 [1,0,5,10,6,2,9,0,4,3] [] [] t120073 = true := by
  dsimp only [t120073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157120_ok]
  decide +kernel
def t120072 : CertTree := (.conflictDup 0 2 5 7)
theorem t120072_ok : checkTreeNode 11 72 11 [1,10,5,0,6,2,9,0,4,3] [] [] t120072 = true := by
  decide +kernel
def t120071 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t120071_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,9,0,4,3] [10] [] t120071 = true := by
  decide +kernel
def t120070 : CertTree := (.conflictDup 3 6 7 10)
theorem t120070_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,0,10,4,3] [] [] t120070 = true := by
  decide +kernel
def t120069 : CertTree := (.branch false t157117 [(1,t157118),(7,t157119)])
theorem t120069_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,10,0,4,3] [] [] t120069 = true := by
  dsimp only [t120069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157117_ok,t157118_ok,t157119_ok]
  decide +kernel
def t120068 : CertTree := (.conflictDup 1 3 3 5)
theorem t120068_ok : checkTreeNode 11 72 11 [1,10,5,9,6,2,0,0,4,3] [] [] t120068 = true := by
  decide +kernel
def t120067 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t120067_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,0,0,4,3] [10] [] t120067 = true := by
  decide +kernel
def t120066 : CertTree := (.branch false t157113 [(3,t157114),(6,t157115),(7,t157116)])
theorem t120066_ok : checkTreeNode 11 72 11 [1,9,5,0,6,2,0,0,4,3] [] [] t120066 = true := by
  dsimp only [t120066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157113_ok,t157114_ok,t157115_ok,t157116_ok]
  decide +kernel
def t120065 : CertTree := (.conflictDup 0 3 7 9)
theorem t120065_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,0,10,4,3] [] [] t120065 = true := by
  decide +kernel
def t120064 : CertTree := (.advance 2 4 t157112)
theorem t120064_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,10,0,4,3] [] [] t120064 = true := by
  dsimp only [t120064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157112_ok]
  decide +kernel
def t120063 : CertTree := (.dual 5 [(1,p 0xa9e39cc),(1,p 0x99e39cc)] [])
theorem t120063_ok : checkTreeNode 11 72 11 [1,8,5,6,10,2,0,0,4,3] [] [] t120063 = true := by
  decide +kernel
def t120062 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t120062_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,0,0,4,3] [10] [] t120062 = true := by
  decide +kernel
def t81605 : CertTree := (.branch false t120117 [(1,t120118),(2,t120119),(3,t120120),(6,t120121)])
theorem t81605_ok : checkTreeNode 11 72 10 [1,0,0,0,6,2,0,5,4,3] [] [] t81605 = true := by
  dsimp only [t81605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120117_ok,t120118_ok,t120119_ok,t120120_ok,t120121_ok]
  decide +kernel
def t81604 : CertTree := (.advance 4 6 t120116)
theorem t81604_ok : checkTreeNode 11 72 10 [1,0,0,6,8,2,0,5,4,3] [] [] t81604 = true := by
  dsimp only [t81604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120116_ok]
  decide +kernel
def t81603 : CertTree := (.branch false t120112 [(1,t120113),(4,t120114),(6,t120115)])
theorem t81603_ok : checkTreeNode 11 72 10 [1,0,8,6,0,2,0,5,4,3] [] [] t81603 = true := by
  dsimp only [t81603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120112_ok,t120113_ok,t120114_ok,t120115_ok]
  decide +kernel
def t81602 : CertTree := (.advance 4 6 t120111)
theorem t81602_ok : checkTreeNode 11 72 10 [1,0,6,0,8,2,0,5,4,3] [] [] t81602 = true := by
  dsimp only [t81602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120111_ok]
  decide +kernel
def t81601 : CertTree := (.branch false t120107 [(1,t120108),(4,t120109),(6,t120110)])
theorem t81601_ok : checkTreeNode 11 72 10 [1,0,6,8,0,2,0,5,4,3] [] [] t81601 = true := by
  dsimp only [t81601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120107_ok,t120108_ok,t120109_ok,t120110_ok]
  decide +kernel
def t81600 : CertTree := (.advance 7 9 t120106)
theorem t81600_ok : checkTreeNode 11 72 10 [1,8,0,5,0,2,0,6,4,3] [] [] t81600 = true := by
  dsimp only [t81600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120106_ok]
  decide +kernel
def t81599 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t81599_ok : checkTreeNode 11 72 10 [1,0,0,5,0,2,6,9,4,3] [] [] t81599 = true := by
  decide +kernel
def t81598 : CertTree := (.branch false t120102 [(1,t120103),(2,t120104),(7,t120105)])
theorem t81598_ok : checkTreeNode 11 72 10 [1,0,0,5,9,2,6,0,4,3] [] [] t81598 = true := by
  dsimp only [t81598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120102_ok,t120103_ok,t120104_ok,t120105_ok]
  decide +kernel
def t81597 : CertTree := (.branch false t120098 [(1,t120099),(4,t120100),(7,t120101)])
theorem t81597_ok : checkTreeNode 11 72 10 [1,0,9,5,0,2,6,0,4,3] [] [] t81597 = true := by
  dsimp only [t81597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120098_ok,t120099_ok,t120100_ok,t120101_ok]
  decide +kernel
def t81596 : CertTree := (.advance 0 2 t120097)
theorem t81596_ok : checkTreeNode 11 72 10 [1,9,0,5,0,2,6,0,4,3] [] [] t81596 = true := by
  dsimp only [t81596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120097_ok]
  decide +kernel
def t81595 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t81595_ok : checkTreeNode 11 72 10 [1,0,0,5,0,2,6,0,4,3] [9] [] t81595 = true := by
  decide +kernel
def t81594 : CertTree := (.conflictDup 3 6 7 9)
theorem t81594_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,0,9,4,3] [] [] t81594 = true := by
  decide +kernel
def t81593 : CertTree := (.conflictDup 3 5 5 7)
theorem t81593_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,9,0,4,3] [] [] t81593 = true := by
  decide +kernel
def t81592 : CertTree := (.branch false t120093 [(1,t120094),(6,t120095),(7,t120096)])
theorem t81592_ok : checkTreeNode 11 72 10 [1,0,9,5,6,2,0,0,4,3] [] [] t81592 = true := by
  dsimp only [t81592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120093_ok,t120094_ok,t120095_ok,t120096_ok]
  decide +kernel
def t81591 : CertTree := (.advance 0 2 t120092)
theorem t81591_ok : checkTreeNode 11 72 10 [1,9,0,5,6,2,0,0,4,3] [] [] t81591 = true := by
  dsimp only [t81591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120092_ok]
  decide +kernel
def t81590 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t81590_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,0,0,4,3] [9] [] t81590 = true := by
  decide +kernel
def t81589 : CertTree := (.conflictDup 2 4 5 7)
theorem t81589_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,9,8,4,3] [] [] t81589 = true := by
  decide +kernel
def t81588 : CertTree := (.conflictDup 2 4 4 6)
theorem t81588_ok : checkTreeNode 11 72 10 [1,0,6,5,9,2,0,8,4,3] [] [] t81588 = true := by
  decide +kernel
def t81587 : CertTree := (.conflictDup 1 3 7 10)
theorem t81587_ok : checkTreeNode 11 72 10 [1,9,6,5,0,2,0,8,4,3] [] [] t81587 = true := by
  decide +kernel
def t81586 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t81586_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,0,8,4,3] [9] [] t81586 = true := by
  decide +kernel
def t81585 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t81585_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,8,9,4,3] [] [] t81585 = true := by
  decide +kernel
def t81584 : CertTree := (.conflictDup 2 4 4 6)
theorem t81584_ok : checkTreeNode 11 72 10 [1,0,6,5,9,2,8,0,4,3] [] [] t81584 = true := by
  decide +kernel
def t81583 : CertTree := (.conflictDup 0 2 5 7)
theorem t81583_ok : checkTreeNode 11 72 10 [1,9,6,5,0,2,8,0,4,3] [] [] t81583 = true := by
  decide +kernel
def t81582 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81582_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,8,0,4,3] [9] [] t81582 = true := by
  decide +kernel
def t81581 : CertTree := (.conflictDup 3 5 7 9)
theorem t81581_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,0,9,4,3] [] [] t81581 = true := by
  decide +kernel
def t81580 : CertTree := (.conflictDup 2 4 5 7)
theorem t81580_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,9,0,4,3] [] [] t81580 = true := by
  decide +kernel
def t81579 : CertTree := (.conflictDup 0 2 4 6)
theorem t81579_ok : checkTreeNode 11 72 10 [1,9,6,5,8,2,0,0,4,3] [] [] t81579 = true := by
  decide +kernel
def t81578 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t81578_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,0,0,4,3] [9] [] t81578 = true := by
  decide +kernel
def t81577 : CertTree := (.branch false t120088 [(4,t120089),(6,t120090),(7,t120091)])
theorem t81577_ok : checkTreeNode 11 72 10 [1,8,6,5,0,2,0,0,4,3] [] [] t81577 = true := by
  dsimp only [t81577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120088_ok,t120089_ok,t120090_ok,t120091_ok]
  decide +kernel
def t81576 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t81576_ok : checkTreeNode 11 72 10 [1,0,5,0,0,2,6,9,4,3] [] [] t81576 = true := by
  decide +kernel
def t81575 : CertTree := (.branch false t120084 [(1,t120085),(3,t120086),(7,t120087)])
theorem t81575_ok : checkTreeNode 11 72 10 [1,0,5,0,9,2,6,0,4,3] [] [] t81575 = true := by
  dsimp only [t81575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120084_ok,t120085_ok,t120086_ok,t120087_ok]
  decide +kernel
def t81574 : CertTree := (.branch false t120080 [(1,t120081),(4,t120082),(7,t120083)])
theorem t81574_ok : checkTreeNode 11 72 10 [1,0,5,9,0,2,6,0,4,3] [] [] t81574 = true := by
  dsimp only [t81574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120080_ok,t120081_ok,t120082_ok,t120083_ok]
  decide +kernel
def t81573 : CertTree := (.advance 0 2 t120079)
theorem t81573_ok : checkTreeNode 11 72 10 [1,9,5,0,0,2,6,0,4,3] [] [] t81573 = true := by
  dsimp only [t81573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120079_ok]
  decide +kernel
def t81572 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t81572_ok : checkTreeNode 11 72 10 [1,0,5,0,0,2,6,0,4,3] [9] [] t81572 = true := by
  decide +kernel
def t81571 : CertTree := (.branch false t120075 [(1,t120076),(3,t120077),(6,t120078)])
theorem t81571_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,9,4,3] [] [] t81571 = true := by
  dsimp only [t81571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120075_ok,t120076_ok,t120077_ok,t120078_ok]
  decide +kernel
def t81570 : CertTree := (.branch false t120071 [(1,t120072),(3,t120073),(7,t120074)])
theorem t81570_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,9,0,4,3] [] [] t81570 = true := by
  dsimp only [t81570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120071_ok,t120072_ok,t120073_ok,t120074_ok]
  decide +kernel
def t81569 : CertTree := (.branch false t120067 [(1,t120068),(6,t120069),(7,t120070)])
theorem t81569_ok : checkTreeNode 11 72 10 [1,0,5,9,6,2,0,0,4,3] [] [] t81569 = true := by
  dsimp only [t81569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120067_ok,t120068_ok,t120069_ok,t120070_ok]
  decide +kernel
def t81568 : CertTree := (.advance 0 2 t120066)
theorem t81568_ok : checkTreeNode 11 72 10 [1,9,5,0,6,2,0,0,4,3] [] [] t81568 = true := by
  dsimp only [t81568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120066_ok]
  decide +kernel
def t81567 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t81567_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,0,4,3] [9] [] t81567 = true := by
  decide +kernel
def t81566 : CertTree := (.conflictDup 2 4 5 7)
theorem t81566_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,9,8,4,3] [] [] t81566 = true := by
  decide +kernel
def t81565 : CertTree := (.conflictDup 3 5 7 10)
theorem t81565_ok : checkTreeNode 11 72 10 [1,0,5,6,9,2,0,8,4,3] [] [] t81565 = true := by
  decide +kernel
def t81564 : CertTree := (.conflictDup 0 3 7 10)
theorem t81564_ok : checkTreeNode 11 72 10 [1,9,5,6,0,2,0,8,4,3] [] [] t81564 = true := by
  decide +kernel
def t81563 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t81563_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,0,8,4,3] [9] [] t81563 = true := by
  decide +kernel
def t81562 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t81562_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,8,9,4,3] [] [] t81562 = true := by
  decide +kernel
def t81561 : CertTree := (.conflictDup 2 4 4 6)
theorem t81561_ok : checkTreeNode 11 72 10 [1,0,5,6,9,2,8,0,4,3] [] [] t81561 = true := by
  decide +kernel
def t81560 : CertTree := (.conflictDup 0 2 5 7)
theorem t81560_ok : checkTreeNode 11 72 10 [1,9,5,6,0,2,8,0,4,3] [] [] t81560 = true := by
  decide +kernel
def t81559 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81559_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,8,0,4,3] [9] [] t81559 = true := by
  decide +kernel
def t81558 : CertTree := (.conflictDup 3 6 7 10)
theorem t81558_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,0,9,4,3] [] [] t81558 = true := by
  decide +kernel
def t81557 : CertTree := (.conflictDup 2 4 5 7)
theorem t81557_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,9,0,4,3] [] [] t81557 = true := by
  decide +kernel
def t81556 : CertTree := (.conflictDup 0 2 4 6)
theorem t81556_ok : checkTreeNode 11 72 10 [1,9,5,6,8,2,0,0,4,3] [] [] t81556 = true := by
  decide +kernel
def t81555 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t81555_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,0,0,4,3] [9] [] t81555 = true := by
  decide +kernel
def t81554 : CertTree := (.branch false t120062 [(4,t120063),(6,t120064),(7,t120065)])
theorem t81554_ok : checkTreeNode 11 72 10 [1,8,5,6,0,2,0,0,4,3] [] [] t81554 = true := by
  dsimp only [t81554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120062_ok,t120063_ok,t120064_ok,t120065_ok]
  decide +kernel
def t47740 : CertTree := (.advance 7 9 t81605)
theorem t47740_ok : checkTreeNode 11 72 9 [1,0,0,0,6,2,0,5,4,3] [] [] t47740 = true := by
  dsimp only [t47740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81605_ok]
  decide +kernel
def t47739 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t47739_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,8,5,4,3] [] [] t47739 = true := by
  decide +kernel
def t47738 : CertTree := (.advance 7 9 t81604)
theorem t47738_ok : checkTreeNode 11 72 9 [1,0,0,6,8,2,0,5,4,3] [] [] t47738 = true := by
  dsimp only [t47738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81604_ok]
  decide +kernel
def t47737 : CertTree := (.advance 7 9 t81603)
theorem t47737_ok : checkTreeNode 11 72 9 [1,0,8,6,0,2,0,5,4,3] [] [] t47737 = true := by
  dsimp only [t47737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81603_ok]
  decide +kernel
def t47736 : CertTree := (.conflictDup 0 2 7 9)
theorem t47736_ok : checkTreeNode 11 72 9 [1,8,0,6,0,2,0,5,4,3] [] [] t47736 = true := by
  decide +kernel
def t47735 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t47735_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,0,5,4,3] [8] [] t47735 = true := by
  decide +kernel
def t47734 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47734_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,8,5,4,3] [] [] t47734 = true := by
  decide +kernel
def t47733 : CertTree := (.advance 7 9 t81602)
theorem t47733_ok : checkTreeNode 11 72 9 [1,0,6,0,8,2,0,5,4,3] [] [] t47733 = true := by
  dsimp only [t47733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81602_ok]
  decide +kernel
def t47732 : CertTree := (.advance 7 9 t81601)
theorem t47732_ok : checkTreeNode 11 72 9 [1,0,6,8,0,2,0,5,4,3] [] [] t47732 = true := by
  dsimp only [t47732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81601_ok]
  decide +kernel
def t47731 : CertTree := (.conflictDup 0 2 7 9)
theorem t47731_ok : checkTreeNode 11 72 9 [1,8,6,0,0,2,0,5,4,3] [] [] t47731 = true := by
  decide +kernel
def t47730 : CertTree := (.dual 8 [(1,p 0x2a41cc3cd1483122082),(1,p 0xe738d10840a1082)] [])
theorem t47730_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,0,5,4,3] [8] [] t47730 = true := by
  decide +kernel
def t47729 : CertTree := (.conflictDup 5 7 7 9)
theorem t47729_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,8,6,4,3] [] [] t47729 = true := by
  decide +kernel
def t47728 : CertTree := (.conflictDup 3 5 7 10)
theorem t47728_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,0,6,4,3] [] [] t47728 = true := by
  decide +kernel
def t47727 : CertTree := (.conflictDup 2 4 7 10)
theorem t47727_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,0,6,4,3] [] [] t47727 = true := by
  decide +kernel
def t47726 : CertTree := (.advance 0 2 t81600)
theorem t47726_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,0,6,4,3] [] [] t47726 = true := by
  dsimp only [t47726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81600_ok]
  decide +kernel
def t47725 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t47725_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,0,6,4,3] [8] [] t47725 = true := by
  decide +kernel
def t47724 : CertTree := (.branch false t81595 [(1,t81596),(2,t81597),(4,t81598),(7,t81599)])
theorem t47724_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,6,0,4,3] [] [] t47724 = true := by
  dsimp only [t47724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81595_ok,t81596_ok,t81597_ok,t81598_ok,t81599_ok]
  decide +kernel
def t47723 : CertTree := (.branch false t81590 [(1,t81591),(2,t81592),(6,t81593),(7,t81594)])
theorem t47723_ok : checkTreeNode 11 72 9 [1,0,0,5,6,2,0,0,4,3] [] [] t47723 = true := by
  dsimp only [t47723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81590_ok,t81591_ok,t81592_ok,t81593_ok,t81594_ok]
  decide +kernel
def t47722 : CertTree := (.branch false t81586 [(1,t81587),(4,t81588),(6,t81589)])
theorem t47722_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,0,8,4,3] [] [] t47722 = true := by
  dsimp only [t47722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81586_ok,t81587_ok,t81588_ok,t81589_ok]
  decide +kernel
def t47721 : CertTree := (.branch false t81582 [(1,t81583),(4,t81584),(7,t81585)])
theorem t47721_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,8,0,4,3] [] [] t47721 = true := by
  dsimp only [t47721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81582_ok,t81583_ok,t81584_ok,t81585_ok]
  decide +kernel
def t47720 : CertTree := (.branch false t81578 [(1,t81579),(6,t81580),(7,t81581)])
theorem t47720_ok : checkTreeNode 11 72 9 [1,0,6,5,8,2,0,0,4,3] [] [] t47720 = true := by
  dsimp only [t47720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81578_ok,t81579_ok,t81580_ok,t81581_ok]
  decide +kernel
def t47719 : CertTree := (.advance 0 2 t81577)
theorem t47719_ok : checkTreeNode 11 72 9 [1,8,6,5,0,2,0,0,4,3] [] [] t47719 = true := by
  dsimp only [t47719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81577_ok]
  decide +kernel
def t47718 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47718_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,0,0,4,3] [8] [] t47718 = true := by
  decide +kernel
def t47717 : CertTree := (.conflictDup 5 7 7 9)
theorem t47717_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,8,6,4,3] [] [] t47717 = true := by
  decide +kernel
def t47716 : CertTree := (.conflictDup 4 6 7 9)
theorem t47716_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,0,6,4,3] [] [] t47716 = true := by
  decide +kernel
def t47715 : CertTree := (.conflictDup 2 4 7 10)
theorem t47715_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,0,6,4,3] [] [] t47715 = true := by
  decide +kernel
def t47714 : CertTree := (.conflictDup 1 3 7 10)
theorem t47714_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,0,6,4,3] [] [] t47714 = true := by
  decide +kernel
def t47713 : CertTree := (.dual 8 [(1,p 0x2a41cc3cd1483122082),(1,p 0xe738d10840a1082)] [])
theorem t47713_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,0,6,4,3] [8] [] t47713 = true := by
  decide +kernel
def t47712 : CertTree := (.branch false t81572 [(1,t81573),(3,t81574),(4,t81575),(7,t81576)])
theorem t47712_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,6,0,4,3] [] [] t47712 = true := by
  dsimp only [t47712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81572_ok,t81573_ok,t81574_ok,t81575_ok,t81576_ok]
  decide +kernel
def t47711 : CertTree := (.branch false t81567 [(1,t81568),(3,t81569),(6,t81570),(7,t81571)])
theorem t47711_ok : checkTreeNode 11 72 9 [1,0,5,0,6,2,0,0,4,3] [] [] t47711 = true := by
  dsimp only [t47711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81567_ok,t81568_ok,t81569_ok,t81570_ok,t81571_ok]
  decide +kernel
def t47710 : CertTree := (.branch false t81563 [(1,t81564),(4,t81565),(6,t81566)])
theorem t47710_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,0,8,4,3] [] [] t47710 = true := by
  dsimp only [t47710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81563_ok,t81564_ok,t81565_ok,t81566_ok]
  decide +kernel
def t47709 : CertTree := (.branch false t81559 [(1,t81560),(4,t81561),(7,t81562)])
theorem t47709_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,8,0,4,3] [] [] t47709 = true := by
  dsimp only [t47709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81559_ok,t81560_ok,t81561_ok,t81562_ok]
  decide +kernel
def t47708 : CertTree := (.branch false t81555 [(1,t81556),(6,t81557),(7,t81558)])
theorem t47708_ok : checkTreeNode 11 72 9 [1,0,5,6,8,2,0,0,4,3] [] [] t47708 = true := by
  dsimp only [t47708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81555_ok,t81556_ok,t81557_ok,t81558_ok]
  decide +kernel
def t47707 : CertTree := (.advance 0 2 t81554)
theorem t47707_ok : checkTreeNode 11 72 9 [1,8,5,6,0,2,0,0,4,3] [] [] t47707 = true := by
  dsimp only [t47707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81554_ok]
  decide +kernel
def t47706 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47706_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,0,0,4,3] [8] [] t47706 = true := by
  decide +kernel
def t24008 : CertTree := (.advance 4 6 t47740)
theorem t24008_ok : checkTreeNode 11 72 8 [1,0,0,0,6,2,0,5,4,3] [] [] t24008 = true := by
  dsimp only [t24008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47740_ok]
  decide +kernel
def t24007 : CertTree := (.branch false t47735 [(1,t47736),(2,t47737),(4,t47738),(6,t47739)])
theorem t24007_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,5,4,3] [] [] t24007 = true := by
  dsimp only [t24007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47735_ok,t47736_ok,t47737_ok,t47738_ok,t47739_ok]
  decide +kernel
def t24006 : CertTree := (.branch false t47730 [(1,t47731),(3,t47732),(4,t47733),(6,t47734)])
theorem t24006_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,5,4,3] [] [] t24006 = true := by
  dsimp only [t24006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47730_ok,t47731_ok,t47732_ok,t47733_ok,t47734_ok]
  decide +kernel
def t24005 : CertTree := (.branch false t47725 [(1,t47726),(2,t47727),(4,t47728),(6,t47729)])
theorem t24005_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,6,4,3] [] [] t24005 = true := by
  dsimp only [t24005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47725_ok,t47726_ok,t47727_ok,t47728_ok,t47729_ok]
  decide +kernel
def t24004 : CertTree := (.advance 5 7 t47724)
theorem t24004_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,6,0,4,3] [] [] t24004 = true := by
  dsimp only [t24004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47724_ok]
  decide +kernel
def t24003 : CertTree := (.advance 4 6 t47723)
theorem t24003_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,0,4,3] [] [] t24003 = true := by
  dsimp only [t24003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47723_ok]
  decide +kernel
def t24002 : CertTree := (.branch false t47718 [(1,t47719),(4,t47720),(6,t47721),(7,t47722)])
theorem t24002_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,0,4,3] [] [] t24002 = true := by
  dsimp only [t24002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47718_ok,t47719_ok,t47720_ok,t47721_ok,t47722_ok]
  decide +kernel
def t24001 : CertTree := (.branch false t47713 [(1,t47714),(3,t47715),(4,t47716),(6,t47717)])
theorem t24001_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,6,4,3] [] [] t24001 = true := by
  dsimp only [t24001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47713_ok,t47714_ok,t47715_ok,t47716_ok,t47717_ok]
  decide +kernel
def t24000 : CertTree := (.advance 5 7 t47712)
theorem t24000_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,6,0,4,3] [] [] t24000 = true := by
  dsimp only [t24000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47712_ok]
  decide +kernel
def t23999 : CertTree := (.advance 4 6 t47711)
theorem t23999_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,0,4,3] [] [] t23999 = true := by
  dsimp only [t23999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47711_ok]
  decide +kernel
def t23998 : CertTree := (.branch false t47706 [(1,t47707),(4,t47708),(6,t47709),(7,t47710)])
theorem t23998_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,0,4,3] [] [] t23998 = true := by
  dsimp only [t23998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47706_ok,t47707_ok,t47708_ok,t47709_ok,t47710_ok]
  decide +kernel
def t9467 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t9467_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,5,4,3] [] [] t9467 = true := by
  decide +kernel
def t9466 : CertTree := (.advance 8 10 t24008)
theorem t9466_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,5,4,3] [] [] t9466 = true := by
  dsimp only [t9466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24008_ok]
  decide +kernel
def t9465 : CertTree := (.advance 8 10 t24007)
theorem t9465_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,5,4,3] [] [] t9465 = true := by
  dsimp only [t9465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24007_ok]
  decide +kernel
def t9464 : CertTree := (.advance 8 10 t24006)
theorem t9464_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,5,4,3] [] [] t9464 = true := by
  dsimp only [t9464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24006_ok]
  decide +kernel
def t9463 : CertTree := (.conflictDup 0 2 8 10)
theorem t9463_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,5,4,3] [] [] t9463 = true := by
  decide +kernel
def t9462 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9462_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,5,4,3] [6] [] t9462 = true := by
  decide +kernel
def t9461 : CertTree := (.advance 8 10 t24005)
theorem t9461_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,6,4,3] [] [] t9461 = true := by
  dsimp only [t9461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24005_ok]
  decide +kernel
def t9460 : CertTree := (.advance 8 10 t24004)
theorem t9460_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,0,4,3] [] [] t9460 = true := by
  dsimp only [t9460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24004_ok]
  decide +kernel
def t9459 : CertTree := (.advance 8 10 t24003)
theorem t9459_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,0,4,3] [] [] t9459 = true := by
  dsimp only [t9459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24003_ok]
  decide +kernel
def t9458 : CertTree := (.advance 8 10 t24002)
theorem t9458_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,0,4,3] [] [] t9458 = true := by
  dsimp only [t9458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24002_ok]
  decide +kernel
def t9457 : CertTree := (.conflictDup 0 2 8 10)
theorem t9457_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,0,4,3] [] [] t9457 = true := by
  decide +kernel
def t9456 : CertTree := (.dual 20 [(2,p 0xaaa49cc3c72906922082),(1,p 0xa9e39cc34629048e1882),(2,p 0xa1082)] [])
theorem t9456_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,0,4,3] [6] [] t9456 = true := by
  decide +kernel
def t9455 : CertTree := (.advance 8 10 t24001)
theorem t9455_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,6,4,3] [] [] t9455 = true := by
  dsimp only [t9455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24001_ok]
  decide +kernel
def t9454 : CertTree := (.advance 8 10 t24000)
theorem t9454_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,0,4,3] [] [] t9454 = true := by
  dsimp only [t9454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24000_ok]
  decide +kernel
def t9453 : CertTree := (.advance 8 10 t23999)
theorem t9453_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,0,4,3] [] [] t9453 = true := by
  dsimp only [t9453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23999_ok]
  decide +kernel
def t9452 : CertTree := (.advance 8 10 t23998)
theorem t9452_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,0,4,3] [] [] t9452 = true := by
  dsimp only [t9452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23998_ok]
  decide +kernel
def t9451 : CertTree := (.conflictDup 0 2 8 10)
theorem t9451_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,0,4,3] [] [] t9451 = true := by
  decide +kernel
def t9450 : CertTree := (.dual 10002 [(366,p 0xaaa51cc44f1883162882),(610,p 0xaaa41cc3cd1483122082),(244,p 0xa9e39cc34b10830e1882),(365,p 0x2a78e730d14840e1882),(244,p 0x2278e730d10840e1882)] [])
theorem t9450_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,0,4,3] [6] [] t9450 = true := by
  decide +kernel
def t2899 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f34518828c2),(2,p 0xaaaa9483913cd2c418820c2),(2,p 0x2aa94840f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t2899_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,2,0,0,0] [5] [] t2899 = true := by
  decide +kernel
def t2898 : CertTree := (.branch false t9462 [(1,t9463),(2,t9464),(3,t9465),(4,t9466),(6,t9467)])
theorem t2898_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,5,4,3] [] [] t2898 = true := by
  dsimp only [t2898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9462_ok,t9463_ok,t9464_ok,t9465_ok,t9466_ok,t9467_ok]
  decide +kernel
def t2897 : CertTree := (.conflictDup 5 7 8 10)
theorem t2897_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,0,4,3] [] [] t2897 = true := by
  decide +kernel
def t2896 : CertTree := (.conflictDup 4 6 8 10)
theorem t2896_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,0,4,3] [] [] t2896 = true := by
  decide +kernel
def t2895 : CertTree := (.branch false t9456 [(1,t9457),(2,t9458),(4,t9459),(6,t9460),(7,t9461)])
theorem t2895_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,0,4,3] [] [] t2895 = true := by
  dsimp only [t2895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9456_ok,t9457_ok,t9458_ok,t9459_ok,t9460_ok,t9461_ok]
  decide +kernel
def t2894 : CertTree := (.branch false t9450 [(1,t9451),(3,t9452),(4,t9453),(6,t9454),(7,t9455)])
theorem t2894_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,0,4,3] [] [] t2894 = true := by
  dsimp only [t2894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9450_ok,t9451_ok,t9452_ok,t9453_ok,t9454_ok,t9455_ok]
  decide +kernel
end Pure11L72
