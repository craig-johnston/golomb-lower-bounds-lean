import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210331 : CertTree := (.conflictDup 5 7 7 9)
theorem t210331_ok : checkTreeNode 12 85 17 [1,4,0,6,7,8,10,16,2,9,3] [] [] t210331 = true := by
  decide +kernel
def t210330 : CertTree := (.conflictDup 0 3 3 6)
theorem t210330_ok : checkTreeNode 12 85 17 [1,4,16,6,7,8,10,0,2,9,3] [] [] t210330 = true := by
  decide +kernel
def t210329 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210329_ok : checkTreeNode 12 85 17 [1,4,0,6,7,8,10,0,2,9,3] [16] [] t210329 = true := by
  decide +kernel
def t208669 : CertTree := (.conflictDup 4 6 7 9)
theorem t208669_ok : checkTreeNode 12 85 16 [1,4,0,6,7,10,8,15,2,9,3] [] [] t208669 = true := by
  decide +kernel
def t208668 : CertTree := (.conflictDup 1 4 4 7)
theorem t208668_ok : checkTreeNode 12 85 16 [1,4,15,6,7,10,8,0,2,9,3] [] [] t208668 = true := by
  decide +kernel
def t208667 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208667_ok : checkTreeNode 12 85 16 [1,4,0,6,7,10,8,0,2,9,3] [15] [] t208667 = true := by
  decide +kernel
def t208666 : CertTree := (.branch false t210329 [(2,t210330),(7,t210331)])
theorem t208666_ok : checkTreeNode 12 85 16 [1,4,0,6,7,8,10,0,2,9,3] [] [] t208666 = true := by
  dsimp only [t208666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210329_ok,t210330_ok,t210331_ok]
  decide +kernel
def t203007 : CertTree := (.conflictDup 3 6 7 11)
theorem t203007_ok : checkTreeNode 12 85 15 [1,4,0,6,12,9,7,14,2,8,3] [] [] t203007 = true := by
  decide +kernel
def t203006 : CertTree := (.conflictDup 1 3 3 5)
theorem t203006_ok : checkTreeNode 12 85 15 [1,4,14,6,12,9,7,0,2,8,3] [] [] t203006 = true := by
  decide +kernel
def t203005 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203005_ok : checkTreeNode 12 85 15 [1,4,0,6,12,9,7,0,2,8,3] [14] [] t203005 = true := by
  decide +kernel
def t203004 : CertTree := (.conflictDup 3 6 7 11)
theorem t203004_ok : checkTreeNode 12 85 15 [1,4,0,6,9,12,7,14,2,8,3] [] [] t203004 = true := by
  decide +kernel
def t203003 : CertTree := (.conflictDup 0 3 5 7)
theorem t203003_ok : checkTreeNode 12 85 15 [1,4,14,6,9,12,7,0,2,8,3] [] [] t203003 = true := by
  decide +kernel
def t203002 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203002_ok : checkTreeNode 12 85 15 [1,4,0,6,9,12,7,0,2,8,3] [14] [] t203002 = true := by
  decide +kernel
def t203001 : CertTree := (.conflictDup 5 7 7 9)
theorem t203001_ok : checkTreeNode 12 85 15 [1,4,0,6,12,7,9,14,2,8,3] [] [] t203001 = true := by
  decide +kernel
def t203000 : CertTree := (.conflictDup 0 3 4 6)
theorem t203000_ok : checkTreeNode 12 85 15 [1,4,14,6,12,7,9,0,2,8,3] [] [] t203000 = true := by
  decide +kernel
def t202999 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202999_ok : checkTreeNode 12 85 15 [1,4,0,6,12,7,9,0,2,8,3] [14] [] t202999 = true := by
  decide +kernel
def t202998 : CertTree := (.conflictDup 4 6 7 9)
theorem t202998_ok : checkTreeNode 12 85 15 [1,4,0,6,9,7,12,14,2,8,3] [] [] t202998 = true := by
  decide +kernel
def t202997 : CertTree := (.conflictDup 0 3 5 7)
theorem t202997_ok : checkTreeNode 12 85 15 [1,4,14,6,9,7,12,0,2,8,3] [] [] t202997 = true := by
  decide +kernel
def t202996 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202996_ok : checkTreeNode 12 85 15 [1,4,0,6,9,7,12,0,2,8,3] [14] [] t202996 = true := by
  decide +kernel
def t202995 : CertTree := (.branch false t208667 [(2,t208668),(7,t208669)])
theorem t202995_ok : checkTreeNode 12 85 15 [1,4,0,6,7,10,8,0,2,9,3] [] [] t202995 = true := by
  dsimp only [t202995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208667_ok,t208668_ok,t208669_ok]
  decide +kernel
def t202994 : CertTree := (.advance 4 6 t208666)
theorem t202994_ok : checkTreeNode 12 85 15 [1,4,0,6,7,8,10,0,2,9,3] [] [] t202994 = true := by
  dsimp only [t202994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208666_ok]
  decide +kernel
def t190009 : CertTree := (.branch false t203005 [(2,t203006),(7,t203007)])
theorem t190009_ok : checkTreeNode 12 85 14 [1,4,0,6,12,9,7,0,2,8,3] [] [] t190009 = true := by
  dsimp only [t190009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203005_ok,t203006_ok,t203007_ok]
  decide +kernel
def t190008 : CertTree := (.branch false t203002 [(2,t203003),(7,t203004)])
theorem t190008_ok : checkTreeNode 12 85 14 [1,4,0,6,9,12,7,0,2,8,3] [] [] t190008 = true := by
  dsimp only [t190008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203002_ok,t203003_ok,t203004_ok]
  decide +kernel
def t190007 : CertTree := (.conflictDup 3 6 7 10)
theorem t190007_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,7,13,2,9,3] [] [] t190007 = true := by
  decide +kernel
def t190006 : CertTree := (.conflictDup 0 3 4 6)
theorem t190006_ok : checkTreeNode 12 85 14 [1,4,13,6,10,8,7,0,2,9,3] [] [] t190006 = true := by
  decide +kernel
def t190005 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190005_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,7,0,2,9,3] [13] [] t190005 = true := by
  decide +kernel
def t190004 : CertTree := (.branch false t202999 [(2,t203000),(7,t203001)])
theorem t190004_ok : checkTreeNode 12 85 14 [1,4,0,6,12,7,9,0,2,8,3] [] [] t190004 = true := by
  dsimp only [t190004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202999_ok,t203000_ok,t203001_ok]
  decide +kernel
def t190003 : CertTree := (.branch false t202996 [(2,t202997),(7,t202998)])
theorem t190003_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,12,0,2,8,3] [] [] t190003 = true := by
  dsimp only [t190003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202996_ok,t202997_ok,t202998_ok]
  decide +kernel
def t190002 : CertTree := (.conflictDup 5 7 7 9)
theorem t190002_ok : checkTreeNode 12 85 14 [1,4,0,6,10,7,8,13,2,9,3] [] [] t190002 = true := by
  decide +kernel
def t190001 : CertTree := (.conflictDup 1 3 4 6)
theorem t190001_ok : checkTreeNode 12 85 14 [1,4,13,6,10,7,8,0,2,9,3] [] [] t190001 = true := by
  decide +kernel
def t190000 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190000_ok : checkTreeNode 12 85 14 [1,4,0,6,10,7,8,0,2,9,3] [13] [] t190000 = true := by
  decide +kernel
def t189999 : CertTree := (.advance 8 11 t202995)
theorem t189999_ok : checkTreeNode 12 85 14 [1,4,0,6,7,10,8,0,2,9,3] [] [] t189999 = true := by
  dsimp only [t189999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202995_ok]
  decide +kernel
def t189998 : CertTree := (.advance 8 11 t202994)
theorem t189998_ok : checkTreeNode 12 85 14 [1,4,0,6,7,8,10,0,2,9,3] [] [] t189998 = true := by
  dsimp only [t189998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202994_ok]
  decide +kernel
def t164017 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t164017_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,7,12,2,8,3] [] [] t164017 = true := by
  decide +kernel
def t164016 : CertTree := (.advance 8 11 t190009)
theorem t164016_ok : checkTreeNode 12 85 13 [1,4,0,6,12,9,7,0,2,8,3] [] [] t164016 = true := by
  dsimp only [t164016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190009_ok]
  decide +kernel
def t164015 : CertTree := (.conflictDup 1 3 5 7)
theorem t164015_ok : checkTreeNode 12 85 13 [1,4,12,6,0,9,7,0,2,8,3] [] [] t164015 = true := by
  decide +kernel
def t164014 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164014_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,7,0,2,8,3] [12] [] t164014 = true := by
  decide +kernel
def t164013 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t164013_ok : checkTreeNode 12 85 13 [1,4,0,6,9,0,7,12,2,8,3] [] [] t164013 = true := by
  decide +kernel
def t164012 : CertTree := (.advance 8 11 t190008)
theorem t164012_ok : checkTreeNode 12 85 13 [1,4,0,6,9,12,7,0,2,8,3] [] [] t164012 = true := by
  dsimp only [t164012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190008_ok]
  decide +kernel
def t164011 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t164011_ok : checkTreeNode 12 85 13 [1,4,12,6,9,0,7,0,2,8,3] [] [] t164011 = true := by
  decide +kernel
def t164010 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164010_ok : checkTreeNode 12 85 13 [1,4,0,6,9,0,7,0,2,8,3] [12] [] t164010 = true := by
  decide +kernel
def t164009 : CertTree := (.branch false t190005 [(2,t190006),(7,t190007)])
theorem t164009_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,7,0,2,9,3] [] [] t164009 = true := by
  dsimp only [t164009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190005_ok,t190006_ok,t190007_ok]
  decide +kernel
def t164008 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t164008_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,9,12,2,8,3] [] [] t164008 = true := by
  decide +kernel
def t164007 : CertTree := (.advance 8 11 t190004)
theorem t164007_ok : checkTreeNode 12 85 13 [1,4,0,6,12,7,9,0,2,8,3] [] [] t164007 = true := by
  dsimp only [t164007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190004_ok]
  decide +kernel
def t164006 : CertTree := (.conflictDup 1 3 5 7)
theorem t164006_ok : checkTreeNode 12 85 13 [1,4,12,6,0,7,9,0,2,8,3] [] [] t164006 = true := by
  decide +kernel
def t164005 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164005_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,9,0,2,8,3] [12] [] t164005 = true := by
  decide +kernel
def t164004 : CertTree := (.conflictDup 3 6 7 10)
theorem t164004_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,12,2,8,3] [] [] t164004 = true := by
  decide +kernel
def t164003 : CertTree := (.advance 8 11 t190003)
theorem t164003_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,12,0,2,8,3] [] [] t164003 = true := by
  dsimp only [t164003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190003_ok]
  decide +kernel
def t164002 : CertTree := (.conflictDup 1 3 4 6)
theorem t164002_ok : checkTreeNode 12 85 13 [1,4,12,6,9,7,0,0,2,8,3] [] [] t164002 = true := by
  decide +kernel
def t164001 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t164001_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,0,2,8,3] [12] [] t164001 = true := by
  decide +kernel
def t164000 : CertTree := (.branch false t190000 [(2,t190001),(7,t190002)])
theorem t164000_ok : checkTreeNode 12 85 13 [1,4,0,6,10,7,8,0,2,9,3] [] [] t164000 = true := by
  dsimp only [t164000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190000_ok,t190001_ok,t190002_ok]
  decide +kernel
def t163999 : CertTree := (.advance 3 5 t189999)
theorem t163999_ok : checkTreeNode 12 85 13 [1,4,0,6,7,10,8,0,2,9,3] [] [] t163999 = true := by
  dsimp only [t163999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189999_ok]
  decide +kernel
def t163998 : CertTree := (.advance 3 5 t189998)
theorem t163998_ok : checkTreeNode 12 85 13 [1,4,0,6,7,8,10,0,2,9,3] [] [] t163998 = true := by
  dsimp only [t163998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189998_ok]
  decide +kernel
def t126553 : CertTree := (.conflictDup 3 5 9 11)
theorem t126553_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,0,7,2,11,3] [] [] t126553 = true := by
  decide +kernel
def t126552 : CertTree := (.conflictDup 4 6 6 8)
theorem t126552_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,11,7,2,0,3] [] [] t126552 = true := by
  decide +kernel
def t126551 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t126551_ok : checkTreeNode 12 85 12 [1,4,11,6,8,10,0,7,2,0,3] [] [] t126551 = true := by
  decide +kernel
def t126550 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126550_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,0,7,2,0,3] [11] [] t126550 = true := by
  decide +kernel
def t126549 : CertTree := (.branch false t164014 [(2,t164015),(4,t164016),(7,t164017)])
theorem t126549_ok : checkTreeNode 12 85 12 [1,4,0,6,0,9,7,0,2,8,3] [] [] t126549 = true := by
  dsimp only [t126549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164014_ok,t164015_ok,t164016_ok,t164017_ok]
  decide +kernel
def t126548 : CertTree := (.branch false t164010 [(2,t164011),(5,t164012),(7,t164013)])
theorem t126548_ok : checkTreeNode 12 85 12 [1,4,0,6,9,0,7,0,2,8,3] [] [] t126548 = true := by
  dsimp only [t126548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164010_ok,t164011_ok,t164012_ok,t164013_ok]
  decide +kernel
def t126547 : CertTree := (.advance 9 11 t164009)
theorem t126547_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,7,0,2,9,3] [] [] t126547 = true := by
  dsimp only [t126547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164009_ok]
  decide +kernel
def t126546 : CertTree := (.conflictDup 7 9 9 11)
theorem t126546_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,7,11,2,10,3] [] [] t126546 = true := by
  decide +kernel
def t126545 : CertTree := (.conflictDup 1 3 8 11)
theorem t126545_ok : checkTreeNode 12 85 12 [1,4,11,6,8,9,7,0,2,10,3] [] [] t126545 = true := by
  decide +kernel
def t126544 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t126544_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,7,0,2,10,3] [11] [] t126544 = true := by
  decide +kernel
def t126543 : CertTree := (.branch false t164005 [(2,t164006),(4,t164007),(7,t164008)])
theorem t126543_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,9,0,2,8,3] [] [] t126543 = true := by
  dsimp only [t126543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164005_ok,t164006_ok,t164007_ok,t164008_ok]
  decide +kernel
def t126542 : CertTree := (.branch false t164001 [(2,t164002),(6,t164003),(7,t164004)])
theorem t126542_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,0,2,8,3] [] [] t126542 = true := by
  dsimp only [t126542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164001_ok,t164002_ok,t164003_ok,t164004_ok]
  decide +kernel
def t126541 : CertTree := (.conflictDup 4 6 8 11)
theorem t126541_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,8,2,11,3] [] [] t126541 = true := by
  decide +kernel
def t126540 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t126540_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,11,8,2,0,3] [] [] t126540 = true := by
  decide +kernel
def t126539 : CertTree := (.conflictDup 0 3 4 6)
theorem t126539_ok : checkTreeNode 12 85 12 [1,4,11,6,9,7,0,8,2,0,3] [] [] t126539 = true := by
  decide +kernel
def t126538 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126538_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,8,2,0,3] [11] [] t126538 = true := by
  decide +kernel
def t126537 : CertTree := (.advance 9 11 t164000)
theorem t126537_ok : checkTreeNode 12 85 12 [1,4,0,6,10,7,8,0,2,9,3] [] [] t126537 = true := by
  dsimp only [t126537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164000_ok]
  decide +kernel
def t126536 : CertTree := (.conflictDup 4 6 8 11)
theorem t126536_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,8,2,11,3] [] [] t126536 = true := by
  decide +kernel
def t126535 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t126535_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,11,8,2,0,3] [] [] t126535 = true := by
  decide +kernel
def t126534 : CertTree := (.conflictDup 0 3 4 6)
theorem t126534_ok : checkTreeNode 12 85 12 [1,4,11,6,7,9,0,8,2,0,3] [] [] t126534 = true := by
  decide +kernel
def t126533 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126533_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,8,2,0,3] [11] [] t126533 = true := by
  decide +kernel
def t126532 : CertTree := (.advance 9 11 t163999)
theorem t126532_ok : checkTreeNode 12 85 12 [1,4,0,6,7,10,8,0,2,9,3] [] [] t126532 = true := by
  dsimp only [t126532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163999_ok]
  decide +kernel
def t126531 : CertTree := (.advance 9 11 t163998)
theorem t126531_ok : checkTreeNode 12 85 12 [1,4,0,6,7,8,10,0,2,9,3] [] [] t126531 = true := by
  dsimp only [t126531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163998_ok]
  decide +kernel
def t89565 : CertTree := (.dual 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] [])
theorem t89565_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,7,2,10,3] [] [] t89565 = true := by
  decide +kernel
def t89564 : CertTree := (.dual 20 [(1,p 0xb96a48b5205a8e4c931439882c518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(1,p 0x5cb5245a903c6314318824318818c2)] [])
theorem t89564_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,10,7,2,0,3] [] [] t89564 = true := by
  decide +kernel
def t89563 : CertTree := (.branch false t126550 [(2,t126551),(6,t126552),(9,t126553)])
theorem t89563_ok : checkTreeNode 12 85 11 [1,4,0,6,8,10,0,7,2,0,3] [] [] t89563 = true := by
  dsimp only [t89563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126550_ok,t126551_ok,t126552_ok,t126553_ok]
  decide +kernel
def t89562 : CertTree := (.conflictDup 1 3 3 5)
theorem t89562_ok : checkTreeNode 12 85 11 [1,4,10,6,8,0,0,7,2,0,3] [] [] t89562 = true := by
  decide +kernel
def t89561 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t89561_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,7,2,0,3] [10] [] t89561 = true := by
  decide +kernel
def t89560 : CertTree := (.advance 9 11 t126549)
theorem t89560_ok : checkTreeNode 12 85 11 [1,4,0,6,0,9,7,0,2,8,3] [] [] t89560 = true := by
  dsimp only [t89560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126549_ok]
  decide +kernel
def t89559 : CertTree := (.advance 9 11 t126548)
theorem t89559_ok : checkTreeNode 12 85 11 [1,4,0,6,9,0,7,0,2,8,3] [] [] t89559 = true := by
  dsimp only [t89559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126548_ok]
  decide +kernel
def t89558 : CertTree := (.conflictDup 7 9 9 11)
theorem t89558_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,10,2,9,3] [] [] t89558 = true := by
  decide +kernel
def t89557 : CertTree := (.advance 8 10 t126547)
theorem t89557_ok : checkTreeNode 12 85 11 [1,4,0,6,10,8,7,0,2,9,3] [] [] t89557 = true := by
  dsimp only [t89557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126547_ok]
  decide +kernel
def t89556 : CertTree := (.conflictDup 1 3 8 11)
theorem t89556_ok : checkTreeNode 12 85 11 [1,4,10,6,0,8,7,0,2,9,3] [] [] t89556 = true := by
  decide +kernel
def t89555 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89555_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,0,2,9,3] [10] [] t89555 = true := by
  decide +kernel
def t89554 : CertTree := (.branch false t126544 [(2,t126545),(7,t126546)])
theorem t89554_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,0,2,10,3] [] [] t89554 = true := by
  dsimp only [t89554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126544_ok,t126545_ok,t126546_ok]
  decide +kernel
def t89553 : CertTree := (.conflictDup 4 6 6 8)
theorem t89553_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,10,2,0,3] [] [] t89553 = true := by
  decide +kernel
def t89552 : CertTree := (.conflictDup 2 4 5 7)
theorem t89552_ok : checkTreeNode 12 85 11 [1,4,10,6,8,9,7,0,2,0,3] [] [] t89552 = true := by
  decide +kernel
def t89551 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89551_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,0,2,0,3] [10] [] t89551 = true := by
  decide +kernel
def t89550 : CertTree := (.advance 9 11 t126543)
theorem t89550_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,9,0,2,8,3] [] [] t89550 = true := by
  dsimp only [t89550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126543_ok]
  decide +kernel
def t89549 : CertTree := (.advance 9 11 t126542)
theorem t89549_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,0,2,8,3] [] [] t89549 = true := by
  dsimp only [t89549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126542_ok]
  decide +kernel
def t89548 : CertTree := (.branch false t126538 [(2,t126539),(6,t126540),(9,t126541)])
theorem t89548_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,8,2,0,3] [] [] t89548 = true := by
  dsimp only [t89548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126538_ok,t126539_ok,t126540_ok,t126541_ok]
  decide +kernel
def t89547 : CertTree := (.conflictDup 7 9 9 11)
theorem t89547_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,8,10,2,9,3] [] [] t89547 = true := by
  decide +kernel
def t89546 : CertTree := (.advance 8 10 t126537)
theorem t89546_ok : checkTreeNode 12 85 11 [1,4,0,6,10,7,8,0,2,9,3] [] [] t89546 = true := by
  dsimp only [t89546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126537_ok]
  decide +kernel
def t89545 : CertTree := (.conflictDup 1 3 8 11)
theorem t89545_ok : checkTreeNode 12 85 11 [1,4,10,6,0,7,8,0,2,9,3] [] [] t89545 = true := by
  decide +kernel
def t89544 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89544_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,8,0,2,9,3] [10] [] t89544 = true := by
  decide +kernel
def t89543 : CertTree := (.conflictDup 4 6 8 11)
theorem t89543_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,9,2,10,3] [] [] t89543 = true := by
  decide +kernel
def t89542 : CertTree := (.conflictDup 3 6 6 9)
theorem t89542_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,9,2,0,3] [] [] t89542 = true := by
  decide +kernel
def t89541 : CertTree := (.conflictDup 0 3 4 6)
theorem t89541_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,9,2,0,3] [] [] t89541 = true := by
  decide +kernel
def t89540 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89540_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,9,2,0,3] [10] [] t89540 = true := by
  decide +kernel
def t89539 : CertTree := (.conflictDup 4 6 8 11)
theorem t89539_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,0,2,10,3] [] [] t89539 = true := by
  decide +kernel
def t89538 : CertTree := (.conflictDup 3 6 6 9)
theorem t89538_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,10,2,0,3] [] [] t89538 = true := by
  decide +kernel
def t89537 : CertTree := (.conflictDup 2 4 5 7)
theorem t89537_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,9,0,2,0,3] [] [] t89537 = true := by
  decide +kernel
def t89536 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89536_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,0,2,0,3] [10] [] t89536 = true := by
  decide +kernel
def t89535 : CertTree := (.branch false t126533 [(2,t126534),(6,t126535),(9,t126536)])
theorem t89535_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,8,2,0,3] [] [] t89535 = true := by
  dsimp only [t89535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126533_ok,t126534_ok,t126535_ok,t126536_ok]
  decide +kernel
def t89534 : CertTree := (.conflictDup 7 9 9 11)
theorem t89534_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,8,10,2,9,3] [] [] t89534 = true := by
  decide +kernel
def t89533 : CertTree := (.advance 8 10 t126532)
theorem t89533_ok : checkTreeNode 12 85 11 [1,4,0,6,7,10,8,0,2,9,3] [] [] t89533 = true := by
  dsimp only [t89533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126532_ok]
  decide +kernel
def t89532 : CertTree := (.conflictDup 1 3 8 11)
theorem t89532_ok : checkTreeNode 12 85 11 [1,4,10,6,7,0,8,0,2,9,3] [] [] t89532 = true := by
  decide +kernel
def t89531 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89531_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,8,0,2,9,3] [10] [] t89531 = true := by
  decide +kernel
def t89530 : CertTree := (.conflictDup 3 5 9 11)
theorem t89530_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,0,2,10,3] [] [] t89530 = true := by
  decide +kernel
def t89529 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89529_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,10,2,0,3] [] [] t89529 = true := by
  decide +kernel
def t89528 : CertTree := (.conflictDup 2 4 4 6)
theorem t89528_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,8,0,2,0,3] [] [] t89528 = true := by
  decide +kernel
def t89527 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89527_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,0,2,0,3] [10] [] t89527 = true := by
  decide +kernel
def t89526 : CertTree := (.conflictDup 7 9 9 11)
theorem t89526_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,10,2,9,3] [] [] t89526 = true := by
  decide +kernel
def t89525 : CertTree := (.advance 8 10 t126531)
theorem t89525_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,0,2,9,3] [] [] t89525 = true := by
  dsimp only [t89525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126531_ok]
  decide +kernel
def t89524 : CertTree := (.conflictDup 1 3 8 11)
theorem t89524_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,0,2,9,3] [] [] t89524 = true := by
  decide +kernel
def t89523 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89523_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,0,2,9,3] [10] [] t89523 = true := by
  decide +kernel
def t89522 : CertTree := (.conflictDup 3 5 9 11)
theorem t89522_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,9,2,10,3] [] [] t89522 = true := by
  decide +kernel
def t89521 : CertTree := (.conflictDup 3 6 6 9)
theorem t89521_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,9,2,0,3] [] [] t89521 = true := by
  decide +kernel
def t89520 : CertTree := (.conflictDup 0 3 4 6)
theorem t89520_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,9,2,0,3] [] [] t89520 = true := by
  decide +kernel
def t89519 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89519_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,9,2,0,3] [10] [] t89519 = true := by
  decide +kernel
def t89518 : CertTree := (.conflictDup 3 5 9 11)
theorem t89518_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,0,2,10,3] [] [] t89518 = true := by
  decide +kernel
def t89517 : CertTree := (.conflictDup 3 6 6 9)
theorem t89517_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,10,2,0,3] [] [] t89517 = true := by
  decide +kernel
def t89516 : CertTree := (.conflictDup 0 3 4 6)
theorem t89516_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,9,0,2,0,3] [] [] t89516 = true := by
  decide +kernel
def t89515 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89515_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,0,2,0,3] [10] [] t89515 = true := by
  decide +kernel
def t53685 : CertTree := (.branch false t89561 [(2,t89562),(5,t89563),(6,t89564),(9,t89565)])
theorem t53685_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,7,2,0,3] [] [] t53685 = true := by
  dsimp only [t53685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89561_ok,t89562_ok,t89563_ok,t89564_ok,t89565_ok]
  decide +kernel
def t53684 : CertTree := (.conflictDup 7 9 9 11)
theorem t53684_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,7,9,2,8,3] [] [] t53684 = true := by
  decide +kernel
def t53683 : CertTree := (.advance 8 10 t89560)
theorem t53683_ok : checkTreeNode 12 85 10 [1,4,0,6,0,9,7,0,2,8,3] [] [] t53683 = true := by
  dsimp only [t53683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89560_ok]
  decide +kernel
def t53682 : CertTree := (.advance 8 10 t89559)
theorem t53682_ok : checkTreeNode 12 85 10 [1,4,0,6,9,0,7,0,2,8,3] [] [] t53682 = true := by
  dsimp only [t53682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89559_ok]
  decide +kernel
def t53681 : CertTree := (.conflictDup 1 3 8 11)
theorem t53681_ok : checkTreeNode 12 85 10 [1,4,9,6,0,0,7,0,2,8,3] [] [] t53681 = true := by
  decide +kernel
def t53680 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53680_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,7,0,2,8,3] [9] [] t53680 = true := by
  decide +kernel
def t53679 : CertTree := (.branch false t89555 [(2,t89556),(4,t89557),(7,t89558)])
theorem t53679_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,0,2,9,3] [] [] t53679 = true := by
  dsimp only [t53679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89555_ok,t89556_ok,t89557_ok,t89558_ok]
  decide +kernel
def t53678 : CertTree := (.dual 10003 [(357,p 0x5cb5245a902d472231482c418820c2),(1072,p 0x2e5a922d481e31482c418820c2),(357,p 0xa528314a),(357,p 0xa528294a)] [])
theorem t53678_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,9,2,0,3] [] [] t53678 = true := by
  decide +kernel
def t53677 : CertTree := (.conflictDup 3 5 5 7)
theorem t53677_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,7,0,2,0,3] [] [] t53677 = true := by
  decide +kernel
def t53676 : CertTree := (.conflictDup 2 4 5 7)
theorem t53676_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,7,0,2,0,3] [] [] t53676 = true := by
  decide +kernel
def t53675 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53675_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,0,2,0,3] [9] [] t53675 = true := by
  decide +kernel
def t53674 : CertTree := (.conflictDup 3 5 8 11)
theorem t53674_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,0,2,9,3] [] [] t53674 = true := by
  decide +kernel
def t53673 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53673_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,9,2,0,3] [] [] t53673 = true := by
  decide +kernel
def t53672 : CertTree := (.branch false t89551 [(2,t89552),(7,t89553),(9,t89554)])
theorem t53672_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,7,0,2,0,3] [] [] t53672 = true := by
  dsimp only [t53672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89551_ok,t89552_ok,t89553_ok,t89554_ok]
  decide +kernel
def t53671 : CertTree := (.conflictDup 0 3 3 5)
theorem t53671_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,7,0,2,0,3] [] [] t53671 = true := by
  decide +kernel
def t53670 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53670_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,0,2,0,3] [9] [] t53670 = true := by
  decide +kernel
def t53669 : CertTree := (.conflictDup 7 9 9 11)
theorem t53669_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,9,2,8,3] [] [] t53669 = true := by
  decide +kernel
def t53668 : CertTree := (.advance 8 10 t89550)
theorem t53668_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,0,2,8,3] [] [] t53668 = true := by
  dsimp only [t53668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89550_ok]
  decide +kernel
def t53667 : CertTree := (.advance 8 10 t89549)
theorem t53667_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,0,2,8,3] [] [] t53667 = true := by
  dsimp only [t53667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89549_ok]
  decide +kernel
def t53666 : CertTree := (.conflictDup 1 3 8 11)
theorem t53666_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,0,2,8,3] [] [] t53666 = true := by
  decide +kernel
def t53665 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53665_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,0,2,8,3] [9] [] t53665 = true := by
  decide +kernel
def t53664 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53664_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,8,2,9,3] [] [] t53664 = true := by
  decide +kernel
def t53663 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53663_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,8,2,0,3] [] [] t53663 = true := by
  decide +kernel
def t53662 : CertTree := (.advance 7 9 t89548)
theorem t53662_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,8,2,0,3] [] [] t53662 = true := by
  dsimp only [t53662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89548_ok]
  decide +kernel
def t53661 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t53661_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,8,2,0,3] [] [] t53661 = true := by
  decide +kernel
def t53660 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t53660_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,8,2,0,3] [9] [] t53660 = true := by
  decide +kernel
def t53659 : CertTree := (.branch false t89544 [(2,t89545),(4,t89546),(7,t89547)])
theorem t53659_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,0,2,9,3] [] [] t53659 = true := by
  dsimp only [t53659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89544_ok,t89545_ok,t89546_ok,t89547_ok]
  decide +kernel
def t53658 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53658_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,9,2,0,3] [] [] t53658 = true := by
  decide +kernel
def t53657 : CertTree := (.conflictDup 3 5 5 7)
theorem t53657_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,8,0,2,0,3] [] [] t53657 = true := by
  decide +kernel
def t53656 : CertTree := (.conflictDup 2 4 5 7)
theorem t53656_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,8,0,2,0,3] [] [] t53656 = true := by
  decide +kernel
def t53655 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53655_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,0,2,0,3] [9] [] t53655 = true := by
  decide +kernel
def t53654 : CertTree := (.conflictDup 3 5 8 11)
theorem t53654_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,0,2,9,3] [] [] t53654 = true := by
  decide +kernel
def t53653 : CertTree := (.branch false t89540 [(2,t89541),(6,t89542),(9,t89543)])
theorem t53653_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,9,2,0,3] [] [] t53653 = true := by
  dsimp only [t53653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89540_ok,t89541_ok,t89542_ok,t89543_ok]
  decide +kernel
def t53652 : CertTree := (.branch false t89536 [(2,t89537),(7,t89538),(9,t89539)])
theorem t53652_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,9,0,2,0,3] [] [] t53652 = true := by
  dsimp only [t53652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89536_ok,t89537_ok,t89538_ok,t89539_ok]
  decide +kernel
def t53651 : CertTree := (.conflictDup 2 4 4 6)
theorem t53651_ok : checkTreeNode 12 85 10 [1,4,9,6,8,7,0,0,2,0,3] [] [] t53651 = true := by
  decide +kernel
def t53650 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53650_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,0,2,0,3] [9] [] t53650 = true := by
  decide +kernel
def t53649 : CertTree := (.dual 10003 [(1429,p 0x1344631431882c418820c2),(2857,p 0x1e318c)] [])
theorem t53649_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,8,2,9,3] [] [] t53649 = true := by
  decide +kernel
def t53648 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53648_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,8,2,0,3] [] [] t53648 = true := by
  decide +kernel
def t53647 : CertTree := (.advance 7 9 t89535)
theorem t53647_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,8,2,0,3] [] [] t53647 = true := by
  dsimp only [t53647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89535_ok]
  decide +kernel
def t53646 : CertTree := (.conflictDup 1 3 3 5)
theorem t53646_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,8,2,0,3] [] [] t53646 = true := by
  decide +kernel
def t53645 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t53645_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,8,2,0,3] [9] [] t53645 = true := by
  decide +kernel
def t53644 : CertTree := (.branch false t89531 [(2,t89532),(5,t89533),(7,t89534)])
theorem t53644_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,0,2,9,3] [] [] t53644 = true := by
  dsimp only [t53644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89531_ok,t89532_ok,t89533_ok,t89534_ok]
  decide +kernel
def t53643 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53643_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,9,2,0,3] [] [] t53643 = true := by
  decide +kernel
def t53642 : CertTree := (.branch false t89527 [(2,t89528),(7,t89529),(9,t89530)])
theorem t53642_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,8,0,2,0,3] [] [] t53642 = true := by
  dsimp only [t53642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89527_ok,t89528_ok,t89529_ok,t89530_ok]
  decide +kernel
def t53641 : CertTree := (.conflictDup 1 3 3 5)
theorem t53641_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,8,0,2,0,3] [] [] t53641 = true := by
  decide +kernel
def t53640 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53640_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,0,2,0,3] [9] [] t53640 = true := by
  decide +kernel
def t53639 : CertTree := (.branch false t89523 [(2,t89524),(6,t89525),(7,t89526)])
theorem t53639_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,0,2,9,3] [] [] t53639 = true := by
  dsimp only [t53639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89523_ok,t89524_ok,t89525_ok,t89526_ok]
  decide +kernel
def t53638 : CertTree := (.branch false t89519 [(2,t89520),(6,t89521),(9,t89522)])
theorem t53638_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,9,2,0,3] [] [] t53638 = true := by
  dsimp only [t53638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89519_ok,t89520_ok,t89521_ok,t89522_ok]
  decide +kernel
def t53637 : CertTree := (.branch false t89515 [(2,t89516),(7,t89517),(9,t89518)])
theorem t53637_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,9,0,2,0,3] [] [] t53637 = true := by
  dsimp only [t53637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89515_ok,t89516_ok,t89517_ok,t89518_ok]
  decide +kernel
def t53636 : CertTree := (.conflictDup 2 4 4 6)
theorem t53636_ok : checkTreeNode 12 85 10 [1,4,9,6,7,8,0,0,2,0,3] [] [] t53636 = true := by
  decide +kernel
def t53635 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53635_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,0,2,0,3] [9] [] t53635 = true := by
  decide +kernel
def t28570 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t28570_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,7,2,8,3] [] [] t28570 = true := by
  decide +kernel
def t28569 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28569_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,7,2,0,3] [] [] t28569 = true := by
  decide +kernel
def t28568 : CertTree := (.dual 9998 [(769,p 0x172d4916a41324e61e31482c418820c2),(769,p 0x172d4916a41320e61e314824418820c2),(770,p 0xa528294a),(769,p 0x294a)] [])
theorem t28568_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,7,2,0,3] [] [] t28568 = true := by
  decide +kernel
def t28567 : CertTree := (.advance 7 9 t53685)
theorem t28567_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,7,2,0,3] [] [] t28567 = true := by
  dsimp only [t28567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53685_ok]
  decide +kernel
def t28566 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t28566_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,7,2,0,3] [] [] t28566 = true := by
  decide +kernel
def t28565 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t28565_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,7,2,0,3] [8] [] t28565 = true := by
  decide +kernel
def t28564 : CertTree := (.branch false t53680 [(2,t53681),(4,t53682),(5,t53683),(7,t53684)])
theorem t28564_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,0,2,8,3] [] [] t28564 = true := by
  dsimp only [t28564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53680_ok,t53681_ok,t53682_ok,t53683_ok,t53684_ok]
  decide +kernel
def t28563 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28563_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,8,2,0,3] [] [] t28563 = true := by
  decide +kernel
def t28562 : CertTree := (.branch false t53675 [(2,t53676),(4,t53677),(7,t53678),(9,t53679)])
theorem t28562_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,7,0,2,0,3] [] [] t28562 = true := by
  dsimp only [t28562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53675_ok,t53676_ok,t53677_ok,t53678_ok,t53679_ok]
  decide +kernel
def t28561 : CertTree := (.branch false t53670 [(2,t53671),(5,t53672),(7,t53673),(9,t53674)])
theorem t28561_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,7,0,2,0,3] [] [] t28561 = true := by
  dsimp only [t28561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53670_ok,t53671_ok,t53672_ok,t53673_ok,t53674_ok]
  decide +kernel
def t28560 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28560_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,7,0,2,0,3] [] [] t28560 = true := by
  decide +kernel
def t28559 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28559_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,0,2,0,3] [8] [] t28559 = true := by
  decide +kernel
def t28558 : CertTree := (.branch false t53665 [(2,t53666),(4,t53667),(6,t53668),(7,t53669)])
theorem t28558_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,0,2,8,3] [] [] t28558 = true := by
  dsimp only [t28558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53665_ok,t53666_ok,t53667_ok,t53668_ok,t53669_ok]
  decide +kernel
def t28557 : CertTree := (.branch false t53660 [(2,t53661),(4,t53662),(6,t53663),(9,t53664)])
theorem t28557_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,8,2,0,3] [] [] t28557 = true := by
  dsimp only [t28557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53660_ok,t53661_ok,t53662_ok,t53663_ok,t53664_ok]
  decide +kernel
def t28556 : CertTree := (.branch false t53655 [(2,t53656),(4,t53657),(7,t53658),(9,t53659)])
theorem t28556_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,8,0,2,0,3] [] [] t28556 = true := by
  dsimp only [t28556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53655_ok,t53656_ok,t53657_ok,t53658_ok,t53659_ok]
  decide +kernel
def t28555 : CertTree := (.branch false t53650 [(2,t53651),(6,t53652),(7,t53653),(9,t53654)])
theorem t28555_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,0,0,2,0,3] [] [] t28555 = true := by
  dsimp only [t28555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53650_ok,t53651_ok,t53652_ok,t53653_ok,t53654_ok]
  decide +kernel
def t28554 : CertTree := (.dual 10000 [(94,p 0x172d492e992730f1ca40e51862883142),(1132,p 0x5cb524ba641cc3c62902946),(661,p 0x2e5a924511ce61a2948)] [])
theorem t28554_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,0,0,2,0,3] [] [] t28554 = true := by
  decide +kernel
def t28553 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28553_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,0,2,0,3] [8] [] t28553 = true := by
  decide +kernel
def t28552 : CertTree := (.conflictDup 3 5 8 11)
theorem t28552_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,0,2,8,3] [] [] t28552 = true := by
  decide +kernel
def t28551 : CertTree := (.branch false t53645 [(2,t53646),(5,t53647),(6,t53648),(9,t53649)])
theorem t28551_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,8,2,0,3] [] [] t28551 = true := by
  dsimp only [t28551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53645_ok,t53646_ok,t53647_ok,t53648_ok,t53649_ok]
  decide +kernel
def t28550 : CertTree := (.branch false t53640 [(2,t53641),(5,t53642),(7,t53643),(9,t53644)])
theorem t28550_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,8,0,2,0,3] [] [] t28550 = true := by
  dsimp only [t28550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53640_ok,t53641_ok,t53642_ok,t53643_ok,t53644_ok]
  decide +kernel
def t28549 : CertTree := (.branch false t53635 [(2,t53636),(6,t53637),(7,t53638),(9,t53639)])
theorem t28549_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,0,0,2,0,3] [] [] t28549 = true := by
  dsimp only [t28549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53635_ok,t53636_ok,t53637_ok,t53638_ok,t53639_ok]
  decide +kernel
def t28548 : CertTree := (.conflictDup 0 3 3 5)
theorem t28548_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,0,0,2,0,3] [] [] t28548 = true := by
  decide +kernel
def t28547 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28547_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,0,2,0,3] [8] [] t28547 = true := by
  decide +kernel
def t14404 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t14404_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,0,2,7,3] [] [] t14404 = true := by
  decide +kernel
def t14403 : CertTree := (.branch false t28565 [(2,t28566),(4,t28567),(5,t28568),(6,t28569),(9,t28570)])
theorem t14403_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,7,2,0,3] [] [] t14403 = true := by
  dsimp only [t14403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28565_ok,t28566_ok,t28567_ok,t28568_ok,t28569_ok,t28570_ok]
  decide +kernel
def t14402 : CertTree := (.branch false t28559 [(2,t28560),(4,t28561),(5,t28562),(7,t28563),(9,t28564)])
theorem t14402_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,7,0,2,0,3] [] [] t14402 = true := by
  dsimp only [t14402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28559_ok,t28560_ok,t28561_ok,t28562_ok,t28563_ok,t28564_ok]
  decide +kernel
def t14401 : CertTree := (.branch false t28553 [(2,t28554),(4,t28555),(6,t28556),(7,t28557),(9,t28558)])
theorem t14401_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,0,0,2,0,3] [] [] t14401 = true := by
  dsimp only [t14401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28553_ok,t28554_ok,t28555_ok,t28556_ok,t28557_ok,t28558_ok]
  decide +kernel
def t14400 : CertTree := (.branch false t28547 [(2,t28548),(5,t28549),(6,t28550),(7,t28551),(9,t28552)])
theorem t14400_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,0,0,2,0,3] [] [] t14400 = true := by
  dsimp only [t14400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28547_ok,t28548_ok,t28549_ok,t28550_ok,t28551_ok,t28552_ok]
  decide +kernel
def t14399 : CertTree := (.dual 10001 [(263,p 0x2e5a925d74d11ca40c51852882942),(790,p 0xb96a4974d13c62902946),(789,p 0x5cb5248a279a2948)] [])
theorem t14399_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,0,0,2,0,3] [] [] t14399 = true := by
  decide +kernel
def t14398 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t14398_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,0,2,0,3] [7] [] t14398 = true := by
  decide +kernel
def t6686 : CertTree := (.branch false t14398 [(2,t14399),(4,t14400),(5,t14401),(6,t14402),(7,t14403),(9,t14404)])
theorem t6686_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,0,2,0,3] [] [] t6686 = true := by
  dsimp only [t6686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14398_ok,t14399_ok,t14400_ok,t14401_ok,t14402_ok,t14403_ok,t14404_ok]
  decide +kernel
end Pure12L85
