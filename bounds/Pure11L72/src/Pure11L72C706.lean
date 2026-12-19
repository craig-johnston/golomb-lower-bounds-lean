import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222009 : CertTree := (.conflictDup 1 3 6 8)
theorem t222009_ok : checkTreeNode 11 72 15 [1,4,14,13,3,7,12,6,2,9] [] [] t222009 = true := by
  decide +kernel
def t222008 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222008_ok : checkTreeNode 11 72 15 [1,4,0,13,3,7,12,6,2,9] [14] [] t222008 = true := by
  decide +kernel
def t222007 : CertTree := (.conflictDup 1 4 6 10)
theorem t222007_ok : checkTreeNode 11 72 15 [1,4,14,12,3,7,13,6,2,9] [] [] t222007 = true := by
  decide +kernel
def t222006 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222006_ok : checkTreeNode 11 72 15 [1,4,0,12,3,7,13,6,2,9] [14] [] t222006 = true := by
  decide +kernel
def t222005 : CertTree := (.conflictDup 0 5 6 10)
theorem t222005_ok : checkTreeNode 11 72 15 [1,4,14,7,3,13,12,6,2,9] [] [] t222005 = true := by
  decide +kernel
def t222004 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222004_ok : checkTreeNode 11 72 15 [1,4,0,7,3,13,12,6,2,9] [14] [] t222004 = true := by
  decide +kernel
def t222003 : CertTree := (.conflictDup 2 4 6 9)
theorem t222003_ok : checkTreeNode 11 72 15 [1,4,14,7,3,12,13,6,2,9] [] [] t222003 = true := by
  decide +kernel
def t222002 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222002_ok : checkTreeNode 11 72 15 [1,4,0,7,3,12,13,6,2,9] [14] [] t222002 = true := by
  decide +kernel
def t211356 : CertTree := (.branch false t222008 [(2,t222009)])
theorem t211356_ok : checkTreeNode 11 72 14 [1,4,0,13,3,7,12,6,2,9] [] [] t211356 = true := by
  dsimp only [t211356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222008_ok,t222009_ok]
  decide +kernel
def t211355 : CertTree := (.conflictDup 1 3 7 10)
theorem t211355_ok : checkTreeNode 11 72 14 [1,4,13,0,3,7,12,6,2,9] [] [] t211355 = true := by
  decide +kernel
def t211354 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t211354_ok : checkTreeNode 11 72 14 [1,4,0,0,3,7,12,6,2,9] [13] [] t211354 = true := by
  decide +kernel
def t211353 : CertTree := (.branch false t222006 [(2,t222007)])
theorem t211353_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,13,6,2,9] [] [] t211353 = true := by
  dsimp only [t211353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222006_ok,t222007_ok]
  decide +kernel
def t211352 : CertTree := (.conflictDup 1 3 7 10)
theorem t211352_ok : checkTreeNode 11 72 14 [1,4,13,12,3,7,0,6,2,9] [] [] t211352 = true := by
  decide +kernel
def t211351 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211351_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,0,6,2,9] [13] [] t211351 = true := by
  decide +kernel
def t211350 : CertTree := (.branch false t222004 [(2,t222005)])
theorem t211350_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,12,6,2,9] [] [] t211350 = true := by
  dsimp only [t211350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222004_ok,t222005_ok]
  decide +kernel
def t211349 : CertTree := (.conflictDup 1 3 7 10)
theorem t211349_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,12,6,2,9] [] [] t211349 = true := by
  decide +kernel
def t211348 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211348_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,12,6,2,9] [13] [] t211348 = true := by
  decide +kernel
def t211347 : CertTree := (.branch false t222002 [(2,t222003)])
theorem t211347_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,13,6,2,9] [] [] t211347 = true := by
  dsimp only [t211347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222002_ok,t222003_ok]
  decide +kernel
def t211346 : CertTree := (.conflictDup 1 3 7 10)
theorem t211346_ok : checkTreeNode 11 72 14 [1,4,13,7,3,12,0,6,2,9] [] [] t211346 = true := by
  decide +kernel
def t211345 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211345_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,0,6,2,9] [13] [] t211345 = true := by
  decide +kernel
def t211344 : CertTree := (.conflictDup 5 7 7 10)
theorem t211344_ok : checkTreeNode 11 72 14 [1,4,0,8,3,13,6,10,2,7] [] [] t211344 = true := by
  decide +kernel
def t211343 : CertTree := (.conflictDup 1 4 6 10)
theorem t211343_ok : checkTreeNode 11 72 14 [1,4,13,8,3,0,6,10,2,7] [] [] t211343 = true := by
  decide +kernel
def t211342 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211342_ok : checkTreeNode 11 72 14 [1,4,0,8,3,0,6,10,2,7] [13] [] t211342 = true := by
  decide +kernel
def t190468 : CertTree := (.conflictDup 3 5 7 10)
theorem t190468_ok : checkTreeNode 11 72 13 [1,4,0,12,3,11,10,6,2,7] [] [] t190468 = true := by
  decide +kernel
def t190467 : CertTree := (.conflictDup 1 3 6 8)
theorem t190467_ok : checkTreeNode 11 72 13 [1,4,12,0,3,11,10,6,2,7] [] [] t190467 = true := by
  decide +kernel
def t190466 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190466_ok : checkTreeNode 11 72 13 [1,4,0,0,3,11,10,6,2,7] [12] [] t190466 = true := by
  decide +kernel
def t190465 : CertTree := (.conflictDup 4 6 7 10)
theorem t190465_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,10,6,2,7] [] [] t190465 = true := by
  decide +kernel
def t190464 : CertTree := (.conflictDup 1 3 6 8)
theorem t190464_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,10,6,2,7] [] [] t190464 = true := by
  decide +kernel
def t190463 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190463_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,10,6,2,7] [12] [] t190463 = true := by
  decide +kernel
def t190462 : CertTree := (.conflictDup 3 5 7 10)
theorem t190462_ok : checkTreeNode 11 72 13 [1,4,0,12,3,10,11,6,2,7] [] [] t190462 = true := by
  decide +kernel
def t190461 : CertTree := (.conflictDup 0 3 6 8)
theorem t190461_ok : checkTreeNode 11 72 13 [1,4,12,0,3,10,11,6,2,7] [] [] t190461 = true := by
  decide +kernel
def t190460 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190460_ok : checkTreeNode 11 72 13 [1,4,0,0,3,10,11,6,2,7] [12] [] t190460 = true := by
  decide +kernel
def t190459 : CertTree := (.conflictDup 4 6 7 10)
theorem t190459_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,11,6,2,7] [] [] t190459 = true := by
  decide +kernel
def t190458 : CertTree := (.conflictDup 1 4 6 10)
theorem t190458_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,11,6,2,7] [] [] t190458 = true := by
  decide +kernel
def t190457 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190457_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,11,6,2,7] [12] [] t190457 = true := by
  decide +kernel
def t190456 : CertTree := (.branch false t211354 [(2,t211355),(3,t211356)])
theorem t190456_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,12,6,2,9] [] [] t190456 = true := by
  dsimp only [t190456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211354_ok,t211355_ok,t211356_ok]
  decide +kernel
def t190455 : CertTree := (.branch false t211351 [(2,t211352),(6,t211353)])
theorem t190455_ok : checkTreeNode 11 72 13 [1,4,0,12,3,7,0,6,2,9] [] [] t190455 = true := by
  dsimp only [t190455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211351_ok,t211352_ok,t211353_ok]
  decide +kernel
def t190454 : CertTree := (.conflictDup 0 3 7 10)
theorem t190454_ok : checkTreeNode 11 72 13 [1,4,12,0,3,7,0,6,2,9] [] [] t190454 = true := by
  decide +kernel
def t190453 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190453_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,0,6,2,9] [12] [] t190453 = true := by
  decide +kernel
def t190452 : CertTree := (.branch false t211348 [(2,t211349),(5,t211350)])
theorem t190452_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,12,6,2,9] [] [] t190452 = true := by
  dsimp only [t190452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211348_ok,t211349_ok,t211350_ok]
  decide +kernel
def t190451 : CertTree := (.branch false t211345 [(2,t211346),(6,t211347)])
theorem t190451_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,0,6,2,9] [] [] t190451 = true := by
  dsimp only [t190451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211345_ok,t211346_ok,t211347_ok]
  decide +kernel
def t190450 : CertTree := (.conflictDup 0 3 7 10)
theorem t190450_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,0,6,2,9] [] [] t190450 = true := by
  decide +kernel
def t190449 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t190449_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,0,6,2,9] [12] [] t190449 = true := by
  decide +kernel
def t190448 : CertTree := (.conflictDup 3 6 7 10)
theorem t190448_ok : checkTreeNode 11 72 13 [1,4,0,10,3,8,6,12,2,7] [] [] t190448 = true := by
  decide +kernel
def t190447 : CertTree := (.conflictDup 0 3 4 7)
theorem t190447_ok : checkTreeNode 11 72 13 [1,4,12,10,3,8,6,0,2,7] [] [] t190447 = true := by
  decide +kernel
def t190446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190446_ok : checkTreeNode 11 72 13 [1,4,0,10,3,8,6,0,2,7] [12] [] t190446 = true := by
  decide +kernel
def t190445 : CertTree := (.branch false t211342 [(2,t211343),(5,t211344)])
theorem t190445_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,6,10,2,7] [] [] t190445 = true := by
  dsimp only [t190445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211342_ok,t211343_ok,t211344_ok]
  decide +kernel
def t190444 : CertTree := (.conflictDup 3 6 7 10)
theorem t190444_ok : checkTreeNode 11 72 13 [1,4,0,8,3,10,6,12,2,7] [] [] t190444 = true := by
  decide +kernel
def t190443 : CertTree := (.conflictDup 1 3 5 7)
theorem t190443_ok : checkTreeNode 11 72 13 [1,4,12,8,3,10,6,0,2,7] [] [] t190443 = true := by
  decide +kernel
def t190442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190442_ok : checkTreeNode 11 72 13 [1,4,0,8,3,10,6,0,2,7] [12] [] t190442 = true := by
  decide +kernel
def t160734 : CertTree := (.branch false t190466 [(2,t190467),(3,t190468)])
theorem t160734_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,10,6,2,7] [] [] t160734 = true := by
  dsimp only [t160734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190466_ok,t190467_ok,t190468_ok]
  decide +kernel
def t160733 : CertTree := (.branch false t190463 [(2,t190464),(5,t190465)])
theorem t160733_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,10,6,2,7] [] [] t160733 = true := by
  dsimp only [t160733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190463_ok,t190464_ok,t190465_ok]
  decide +kernel
def t160732 : CertTree := (.conflictDup 1 3 7 10)
theorem t160732_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,10,6,2,7] [] [] t160732 = true := by
  decide +kernel
def t160731 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t160731_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,10,6,2,7] [11] [] t160731 = true := by
  decide +kernel
def t160730 : CertTree := (.branch false t190460 [(2,t190461),(3,t190462)])
theorem t160730_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,11,6,2,7] [] [] t160730 = true := by
  dsimp only [t160730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190460_ok,t190461_ok,t190462_ok]
  decide +kernel
def t160729 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160729_ok : checkTreeNode 11 72 12 [1,4,0,11,3,10,0,6,2,7] [] [] t160729 = true := by
  decide +kernel
def t160728 : CertTree := (.conflictDup 1 3 7 10)
theorem t160728_ok : checkTreeNode 11 72 12 [1,4,11,0,3,10,0,6,2,7] [] [] t160728 = true := by
  decide +kernel
def t160727 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160727_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,0,6,2,7] [11] [] t160727 = true := by
  decide +kernel
def t160726 : CertTree := (.branch false t190457 [(2,t190458),(5,t190459)])
theorem t160726_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,11,6,2,7] [] [] t160726 = true := by
  dsimp only [t160726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190457_ok,t190458_ok,t190459_ok]
  decide +kernel
def t160725 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160725_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,0,6,2,7] [] [] t160725 = true := by
  decide +kernel
def t160724 : CertTree := (.conflictDup 1 3 7 10)
theorem t160724_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,0,6,2,7] [] [] t160724 = true := by
  decide +kernel
def t160723 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160723_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,0,6,2,7] [11] [] t160723 = true := by
  decide +kernel
def t160722 : CertTree := (.branch false t190453 [(2,t190454),(3,t190455),(6,t190456)])
theorem t160722_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,0,6,2,9] [] [] t160722 = true := by
  dsimp only [t160722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190453_ok,t190454_ok,t190455_ok,t190456_ok]
  decide +kernel
def t160721 : CertTree := (.branch false t190449 [(2,t190450),(5,t190451),(6,t190452)])
theorem t160721_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,0,6,2,9] [] [] t160721 = true := by
  dsimp only [t160721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190449_ok,t190450_ok,t190451_ok,t190452_ok]
  decide +kernel
def t160720 : CertTree := (.conflictDup 5 7 7 10)
theorem t160720_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,6,8,2,7] [] [] t160720 = true := by
  decide +kernel
def t160719 : CertTree := (.conflictDup 3 5 6 8)
theorem t160719_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,6,8,2,7] [] [] t160719 = true := by
  decide +kernel
def t160718 : CertTree := (.conflictDup 0 3 6 9)
theorem t160718_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,6,8,2,7] [] [] t160718 = true := by
  decide +kernel
def t160717 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t160717_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,6,8,2,7] [11] [] t160717 = true := by
  decide +kernel
def t160716 : CertTree := (.branch false t190446 [(2,t190447),(7,t190448)])
theorem t160716_ok : checkTreeNode 11 72 12 [1,4,0,10,3,8,6,0,2,7] [] [] t160716 = true := by
  dsimp only [t160716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190446_ok,t190447_ok,t190448_ok]
  decide +kernel
def t160715 : CertTree := (.advance 7 9 t190445)
theorem t160715_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,6,10,2,7] [] [] t160715 = true := by
  dsimp only [t160715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190445_ok]
  decide +kernel
def t160714 : CertTree := (.branch false t190442 [(2,t190443),(7,t190444)])
theorem t160714_ok : checkTreeNode 11 72 12 [1,4,0,8,3,10,6,0,2,7] [] [] t160714 = true := by
  dsimp only [t160714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190442_ok,t190443_ok,t190444_ok]
  decide +kernel
def t124398 : CertTree := (.branch false t160731 [(2,t160732),(3,t160733),(5,t160734)])
theorem t124398_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,10,6,2,7] [] [] t124398 = true := by
  dsimp only [t124398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160731_ok,t160732_ok,t160733_ok,t160734_ok]
  decide +kernel
def t124397 : CertTree := (.branch false t160727 [(2,t160728),(3,t160729),(6,t160730)])
theorem t124397_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,0,6,2,7] [] [] t124397 = true := by
  dsimp only [t124397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160727_ok,t160728_ok,t160729_ok,t160730_ok]
  decide +kernel
def t124396 : CertTree := (.branch false t160723 [(2,t160724),(5,t160725),(6,t160726)])
theorem t124396_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,0,6,2,7] [] [] t124396 = true := by
  dsimp only [t124396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160723_ok,t160724_ok,t160725_ok,t160726_ok]
  decide +kernel
def t124395 : CertTree := (.conflictDup 0 3 7 10)
theorem t124395_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,0,6,2,7] [] [] t124395 = true := by
  decide +kernel
def t124394 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t124394_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,0,6,2,7] [10] [] t124394 = true := by
  decide +kernel
def t124393 : CertTree := (.advance 8 10 t160722)
theorem t124393_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,0,6,2,9] [] [] t124393 = true := by
  dsimp only [t124393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160722_ok]
  decide +kernel
def t124392 : CertTree := (.advance 8 10 t160721)
theorem t124392_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,0,6,2,9] [] [] t124392 = true := by
  dsimp only [t124392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160721_ok]
  decide +kernel
def t124391 : CertTree := (.branch false t160717 [(2,t160718),(3,t160719),(5,t160720)])
theorem t124391_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,6,8,2,7] [] [] t124391 = true := by
  dsimp only [t124391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160717_ok,t160718_ok,t160719_ok,t160720_ok]
  decide +kernel
def t124390 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t124390_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,6,10,2,7] [] [] t124390 = true := by
  decide +kernel
def t124389 : CertTree := (.advance 4 6 t160716)
theorem t124389_ok : checkTreeNode 11 72 11 [1,4,0,10,3,8,6,0,2,7] [] [] t124389 = true := by
  dsimp only [t124389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160716_ok]
  decide +kernel
def t124388 : CertTree := (.conflictDup 1 3 5 7)
theorem t124388_ok : checkTreeNode 11 72 11 [1,4,10,0,3,8,6,0,2,7] [] [] t124388 = true := by
  decide +kernel
def t124387 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t124387_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,6,0,2,7] [10] [] t124387 = true := by
  decide +kernel
def t124386 : CertTree := (.advance 3 5 t160715)
theorem t124386_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,6,10,2,7] [] [] t124386 = true := by
  dsimp only [t124386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160715_ok]
  decide +kernel
def t124385 : CertTree := (.advance 3 5 t160714)
theorem t124385_ok : checkTreeNode 11 72 11 [1,4,0,8,3,10,6,0,2,7] [] [] t124385 = true := by
  dsimp only [t124385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160714_ok]
  decide +kernel
def t124384 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t124384_ok : checkTreeNode 11 72 11 [1,4,10,8,3,0,6,0,2,7] [] [] t124384 = true := by
  decide +kernel
def t124383 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124383_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,6,0,2,7] [10] [] t124383 = true := by
  decide +kernel
def t124382 : CertTree := (.conflictDup 1 3 7 9)
theorem t124382_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,6,10,2,7] [] [] t124382 = true := by
  decide +kernel
def t124381 : CertTree := (.conflictDup 0 3 4 6)
theorem t124381_ok : checkTreeNode 11 72 11 [1,4,8,0,3,10,6,0,2,7] [] [] t124381 = true := by
  decide +kernel
def t124380 : CertTree := (.conflictDup 0 3 3 5)
theorem t124380_ok : checkTreeNode 11 72 11 [1,4,8,10,3,0,6,0,2,7] [] [] t124380 = true := by
  decide +kernel
def t124379 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t124379_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,6,0,2,7] [10] [] t124379 = true := by
  decide +kernel
def t85520 : CertTree := (.branch false t124394 [(2,t124395),(3,t124396),(5,t124397),(6,t124398)])
theorem t85520_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,0,6,2,7] [] [] t85520 = true := by
  dsimp only [t85520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124394_ok,t124395_ok,t124396_ok,t124397_ok,t124398_ok]
  decide +kernel
def t85519 : CertTree := (.advance 4 6 t124393)
theorem t85519_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,6,2,9] [] [] t85519 = true := by
  dsimp only [t85519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124393_ok]
  decide +kernel
def t85518 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85518_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,9,6,2,0] [] [] t85518 = true := by
  decide +kernel
def t85517 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t85517_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,0,6,2,0] [] [] t85517 = true := by
  decide +kernel
def t85516 : CertTree := (.dual 10000 [(449,p 0xa94a48a520a94730939478c41862083102),(113,p 0x2a529229482649cc20e51a2106),(3708,p 0xa94a48739c2108)] [])
theorem t85516_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,0,6,2,0] [] [] t85516 = true := by
  decide +kernel
def t85515 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t85515_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,6,2,0] [9] [] t85515 = true := by
  decide +kernel
def t85514 : CertTree := (.advance 3 5 t124392)
theorem t85514_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,6,2,9] [] [] t85514 = true := by
  dsimp only [t85514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124392_ok]
  decide +kernel
def t85513 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t85513_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,9,6,2,0] [] [] t85513 = true := by
  decide +kernel
def t85512 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t85512_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,0,6,2,0] [] [] t85512 = true := by
  decide +kernel
def t85511 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t85511_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,0,6,2,0] [] [] t85511 = true := by
  decide +kernel
def t85510 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t85510_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,6,2,0] [9] [] t85510 = true := by
  decide +kernel
def t85509 : CertTree := (.advance 7 9 t124391)
theorem t85509_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,8,2,7] [] [] t85509 = true := by
  dsimp only [t85509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124391_ok]
  decide +kernel
def t85508 : CertTree := (.branch false t124387 [(2,t124388),(3,t124389),(7,t124390)])
theorem t85508_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,6,0,2,7] [] [] t85508 = true := by
  dsimp only [t85508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124387_ok,t124388_ok,t124389_ok,t124390_ok]
  decide +kernel
def t85507 : CertTree := (.branch false t124383 [(2,t124384),(5,t124385),(7,t124386)])
theorem t85507_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,6,0,2,7] [] [] t85507 = true := by
  dsimp only [t85507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124383_ok,t124384_ok,t124385_ok,t124386_ok]
  decide +kernel
def t85506 : CertTree := (.branch false t124379 [(3,t124380),(5,t124381),(7,t124382)])
theorem t85506_ok : checkTreeNode 11 72 10 [1,4,8,0,3,0,6,0,2,7] [] [] t85506 = true := by
  dsimp only [t85506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124379_ok,t124380_ok,t124381_ok,t124382_ok]
  decide +kernel
def t85505 : CertTree := (.conflictDup 1 3 7 9)
theorem t85505_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,9,2,8] [] [] t85505 = true := by
  decide +kernel
def t85504 : CertTree := (.conflictDup 0 3 4 6)
theorem t85504_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,6,0,2,8] [] [] t85504 = true := by
  decide +kernel
def t85503 : CertTree := (.conflictDup 0 3 3 5)
theorem t85503_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,6,0,2,8] [] [] t85503 = true := by
  decide +kernel
def t85502 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t85502_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,0,2,8] [9] [] t85502 = true := by
  decide +kernel
def t51232 : CertTree := (.advance 8 10 t85520)
theorem t51232_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,6,2,7] [] [] t51232 = true := by
  dsimp only [t51232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85520_ok]
  decide +kernel
def t51231 : CertTree := (.branch false t85515 [(2,t85516),(3,t85517),(6,t85518),(9,t85519)])
theorem t51231_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,6,2,0] [] [] t51231 = true := by
  dsimp only [t51231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85515_ok,t85516_ok,t85517_ok,t85518_ok,t85519_ok]
  decide +kernel
def t51230 : CertTree := (.branch false t85510 [(2,t85511),(5,t85512),(6,t85513),(9,t85514)])
theorem t51230_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,6,2,0] [] [] t51230 = true := by
  dsimp only [t51230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85510_ok,t85511_ok,t85512_ok,t85513_ok,t85514_ok]
  decide +kernel
def t51229 : CertTree := (.advance 8 10 t85509)
theorem t51229_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,8,2,7] [] [] t51229 = true := by
  dsimp only [t51229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85509_ok]
  decide +kernel
def t51228 : CertTree := (.advance 8 10 t85508)
theorem t51228_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,6,0,2,7] [] [] t51228 = true := by
  dsimp only [t51228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85508_ok]
  decide +kernel
def t51227 : CertTree := (.advance 8 10 t85507)
theorem t51227_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,6,0,2,7] [] [] t51227 = true := by
  dsimp only [t51227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85507_ok]
  decide +kernel
def t51226 : CertTree := (.advance 8 10 t85506)
theorem t51226_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,6,0,2,7] [] [] t51226 = true := by
  dsimp only [t51226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85506_ok]
  decide +kernel
def t51225 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51225_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,0,2,7] [8] [] t51225 = true := by
  decide +kernel
def t51224 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t51224_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,7,2,8] [] [] t51224 = true := by
  decide +kernel
def t51223 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51223_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,6,7,2,0] [] [] t51223 = true := by
  decide +kernel
def t51222 : CertTree := (.dual 10000 [(833,p 0xa94a48a520528e4c931439882c518828c2),(834,p 0x2a529229481a318a1c318818c2),(4166,p 0x5294)] [])
theorem t51222_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,6,7,2,0] [] [] t51222 = true := by
  decide +kernel
def t51221 : CertTree := (.conflictDup 0 3 6 8)
theorem t51221_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,6,7,2,0] [] [] t51221 = true := by
  decide +kernel
def t51220 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51220_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,7,2,0] [8] [] t51220 = true := by
  decide +kernel
def t51219 : CertTree := (.conflictDup 4 6 8 10)
theorem t51219_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,0,2,8] [] [] t51219 = true := by
  decide +kernel
def t51218 : CertTree := (.conflictDup 4 6 7 9)
theorem t51218_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,8,2,0] [] [] t51218 = true := by
  decide +kernel
def t51217 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51217_ok : checkTreeNode 11 72 9 [1,4,0,8,3,7,6,0,2,0] [] [] t51217 = true := by
  decide +kernel
def t51216 : CertTree := (.conflictDup 0 3 5 7)
theorem t51216_ok : checkTreeNode 11 72 9 [1,4,8,0,3,7,6,0,2,0] [] [] t51216 = true := by
  decide +kernel
def t51215 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51215_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,0,2,0] [8] [] t51215 = true := by
  decide +kernel
def t51214 : CertTree := (.conflictDup 3 5 8 10)
theorem t51214_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,0,2,8] [] [] t51214 = true := by
  decide +kernel
def t51213 : CertTree := (.conflictDup 3 5 7 9)
theorem t51213_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,8,2,0] [] [] t51213 = true := by
  decide +kernel
def t51212 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51212_ok : checkTreeNode 11 72 9 [1,4,0,7,3,8,6,0,2,0] [] [] t51212 = true := by
  decide +kernel
def t51211 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51211_ok : checkTreeNode 11 72 9 [1,4,8,7,3,0,6,0,2,0] [] [] t51211 = true := by
  decide +kernel
def t51210 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51210_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,0,2,0] [8] [] t51210 = true := by
  decide +kernel
def t51209 : CertTree := (.branch false t85502 [(3,t85503),(5,t85504),(7,t85505)])
theorem t51209_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,0,2,8] [] [] t51209 = true := by
  dsimp only [t51209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85502_ok,t85503_ok,t85504_ok,t85505_ok]
  decide +kernel
def t51208 : CertTree := (.dual 10003 [(465,p 0xa94a48a520528e4c931468a41852082902),(233,p 0x54a52452904c731468a41852082902),(3721,p 0xa94a4863182108)] [])
theorem t51208_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,8,2,0] [] [] t51208 = true := by
  decide +kernel
def t51207 : CertTree := (.conflictDup 1 3 4 6)
theorem t51207_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,6,0,2,0] [] [] t51207 = true := by
  decide +kernel
def t51206 : CertTree := (.conflictDup 1 3 3 5)
theorem t51206_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,6,0,2,0] [] [] t51206 = true := by
  decide +kernel
def t51205 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51205_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,0,2,0] [8] [] t51205 = true := by
  decide +kernel
def t26261 : CertTree := (.advance 7 9 t51232)
theorem t26261_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,6,2,7] [] [] t26261 = true := by
  dsimp only [t26261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51232_ok]
  decide +kernel
def t26260 : CertTree := (.dual 10004 [(455,p 0x15294914a40a51c992628f2c518828c2),(1590,p 0xa94a48a52068c628b1c318818c2),(1137,p 0x15294914a40d18c51618c6)] [])
theorem t26260_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,6,2,0] [] [] t26260 = true := by
  decide +kernel
def t26259 : CertTree := (.advance 7 9 t51231)
theorem t26259_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,6,2,0] [] [] t26259 = true := by
  dsimp only [t26259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51231_ok]
  decide +kernel
def t26258 : CertTree := (.advance 7 9 t51230)
theorem t26258_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,6,2,0] [] [] t26258 = true := by
  dsimp only [t26258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51230_ok]
  decide +kernel
def t26257 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26257_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,6,2,0] [] [] t26257 = true := by
  decide +kernel
def t26256 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t26256_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,6,2,0] [7] [] t26256 = true := by
  decide +kernel
def t26255 : CertTree := (.branch false t51225 [(2,t51226),(3,t51227),(5,t51228),(7,t51229)])
theorem t26255_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,0,2,7] [] [] t26255 = true := by
  dsimp only [t26255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51225_ok,t51226_ok,t51227_ok,t51228_ok,t51229_ok]
  decide +kernel
def t26254 : CertTree := (.branch false t51220 [(2,t51221),(3,t51222),(5,t51223),(9,t51224)])
theorem t26254_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,7,2,0] [] [] t26254 = true := by
  dsimp only [t26254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51220_ok,t51221_ok,t51222_ok,t51223_ok,t51224_ok]
  decide +kernel
def t26253 : CertTree := (.branch false t51215 [(2,t51216),(3,t51217),(7,t51218),(9,t51219)])
theorem t26253_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,6,0,2,0] [] [] t26253 = true := by
  dsimp only [t26253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51215_ok,t51216_ok,t51217_ok,t51218_ok,t51219_ok]
  decide +kernel
def t26252 : CertTree := (.branch false t51210 [(2,t51211),(5,t51212),(7,t51213),(9,t51214)])
theorem t26252_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,6,0,2,0] [] [] t26252 = true := by
  dsimp only [t26252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51210_ok,t51211_ok,t51212_ok,t51213_ok,t51214_ok]
  decide +kernel
def t26251 : CertTree := (.branch false t51205 [(3,t51206),(5,t51207),(7,t51208),(9,t51209)])
theorem t26251_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,6,0,2,0] [] [] t26251 = true := by
  dsimp only [t26251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51205_ok,t51206_ok,t51207_ok,t51208_ok,t51209_ok]
  decide +kernel
def t26250 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t26250_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,0,2,0] [7] [] t26250 = true := by
  decide +kernel
def t10734 : CertTree := (.branch false t26256 [(2,t26257),(3,t26258),(5,t26259),(6,t26260),(9,t26261)])
theorem t10734_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,6,2,0] [] [] t10734 = true := by
  dsimp only [t10734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26256_ok,t26257_ok,t26258_ok,t26259_ok,t26260_ok,t26261_ok]
  decide +kernel
def t10733 : CertTree := (.branch false t26250 [(2,t26251),(3,t26252),(5,t26253),(7,t26254),(9,t26255)])
theorem t10733_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,6,0,2,0] [] [] t10733 = true := by
  dsimp only [t10733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26250_ok,t26251_ok,t26252_ok,t26253_ok,t26254_ok,t26255_ok]
  decide +kernel
end Pure11L72
