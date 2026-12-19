import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229711 : CertTree := (.conflictDup 2 4 7 10)
theorem t229711_ok : checkTreeNode 11 72 17 [6,5,16,1,3,10,12,8,7,2] [] [] t229711 = true := by
  decide +kernel
def t229710 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229710_ok : checkTreeNode 11 72 17 [6,5,0,1,3,10,12,8,7,2] [16] [] t229710 = true := by
  decide +kernel
def t229709 : CertTree := (.conflictDup 2 4 7 10)
theorem t229709_ok : checkTreeNode 11 72 17 [5,7,16,1,3,10,11,9,6,2] [] [] t229709 = true := by
  decide +kernel
def t229708 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229708_ok : checkTreeNode 11 72 17 [5,7,0,1,3,10,11,9,6,2] [16] [] t229708 = true := by
  decide +kernel
def t229707 : CertTree := (.conflictDup 2 4 7 10)
theorem t229707_ok : checkTreeNode 11 72 17 [5,6,16,1,3,10,12,8,7,2] [] [] t229707 = true := by
  decide +kernel
def t229706 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229706_ok : checkTreeNode 11 72 17 [5,6,0,1,3,10,12,8,7,2] [16] [] t229706 = true := by
  decide +kernel
def t228234 : CertTree := (.branch false t229710 [(2,t229711)])
theorem t228234_ok : checkTreeNode 11 72 16 [6,5,0,1,3,10,12,8,7,2] [] [] t228234 = true := by
  dsimp only [t228234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229710_ok,t229711_ok]
  decide +kernel
def t228233 : CertTree := (.branch false t229708 [(2,t229709)])
theorem t228233_ok : checkTreeNode 11 72 16 [5,7,0,1,3,10,11,9,6,2] [] [] t228233 = true := by
  dsimp only [t228233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229708_ok,t229709_ok]
  decide +kernel
def t228232 : CertTree := (.branch false t229706 [(2,t229707)])
theorem t228232_ok : checkTreeNode 11 72 16 [5,6,0,1,3,10,12,8,7,2] [] [] t228232 = true := by
  dsimp only [t228232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229706_ok,t229707_ok]
  decide +kernel
def t225262 : CertTree := (.advance 7 9 t228234)
theorem t225262_ok : checkTreeNode 11 72 15 [6,5,0,1,3,10,12,8,7,2] [] [] t225262 = true := by
  dsimp only [t225262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228234_ok]
  decide +kernel
def t225261 : CertTree := (.advance 7 9 t228233)
theorem t225261_ok : checkTreeNode 11 72 15 [5,7,0,1,3,10,11,9,6,2] [] [] t225261 = true := by
  dsimp only [t225261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228233_ok]
  decide +kernel
def t225260 : CertTree := (.advance 7 9 t228232)
theorem t225260_ok : checkTreeNode 11 72 15 [5,6,0,1,3,10,12,8,7,2] [] [] t225260 = true := by
  dsimp only [t225260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228232_ok]
  decide +kernel
def t219051 : CertTree := (.advance 3 6 t225262)
theorem t219051_ok : checkTreeNode 11 72 14 [6,5,0,1,3,10,12,8,7,2] [] [] t219051 = true := by
  dsimp only [t219051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225262_ok]
  decide +kernel
def t219050 : CertTree := (.advance 3 6 t225261)
theorem t219050_ok : checkTreeNode 11 72 14 [5,7,0,1,3,10,11,9,6,2] [] [] t219050 = true := by
  dsimp only [t219050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225261_ok]
  decide +kernel
def t219049 : CertTree := (.conflictDup 0 3 6 9)
theorem t219049_ok : checkTreeNode 11 72 14 [5,7,13,1,3,11,9,10,6,2] [] [] t219049 = true := by
  decide +kernel
def t219048 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t219048_ok : checkTreeNode 11 72 14 [5,7,0,1,3,11,9,10,6,2] [13] [] t219048 = true := by
  decide +kernel
def t219047 : CertTree := (.advance 3 6 t225260)
theorem t219047_ok : checkTreeNode 11 72 14 [5,6,0,1,3,10,12,8,7,2] [] [] t219047 = true := by
  dsimp only [t219047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225260_ok]
  decide +kernel
def t219046 : CertTree := (.conflictDup 1 3 7 10)
theorem t219046_ok : checkTreeNode 11 72 14 [5,6,13,1,3,12,8,10,7,2] [] [] t219046 = true := by
  decide +kernel
def t219045 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t219045_ok : checkTreeNode 11 72 14 [5,6,0,1,3,12,8,10,7,2] [13] [] t219045 = true := by
  decide +kernel
def t205474 : CertTree := (.conflictDup 4 6 7 9)
theorem t205474_ok : checkTreeNode 11 72 13 [6,5,0,1,3,12,10,8,7,2] [] [] t205474 = true := by
  decide +kernel
def t205473 : CertTree := (.conflictDup 1 3 7 10)
theorem t205473_ok : checkTreeNode 11 72 13 [6,5,12,1,3,0,10,8,7,2] [] [] t205473 = true := by
  decide +kernel
def t205472 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205472_ok : checkTreeNode 11 72 13 [6,5,0,1,3,0,10,8,7,2] [12] [] t205472 = true := by
  decide +kernel
def t205471 : CertTree := (.advance 4 6 t219051)
theorem t205471_ok : checkTreeNode 11 72 13 [6,5,0,1,3,10,12,8,7,2] [] [] t205471 = true := by
  dsimp only [t205471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219051_ok]
  decide +kernel
def t205470 : CertTree := (.conflictDup 1 3 7 10)
theorem t205470_ok : checkTreeNode 11 72 13 [6,5,12,1,3,10,0,8,7,2] [] [] t205470 = true := by
  decide +kernel
def t205469 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205469_ok : checkTreeNode 11 72 13 [6,5,0,1,3,10,0,8,7,2] [12] [] t205469 = true := by
  decide +kernel
def t205468 : CertTree := (.advance 4 6 t219050)
theorem t205468_ok : checkTreeNode 11 72 13 [5,7,0,1,3,10,11,9,6,2] [] [] t205468 = true := by
  dsimp only [t205468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219050_ok]
  decide +kernel
def t205467 : CertTree := (.branch false t219048 [(2,t219049)])
theorem t205467_ok : checkTreeNode 11 72 13 [5,7,0,1,3,11,9,10,6,2] [] [] t205467 = true := by
  dsimp only [t205467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219048_ok,t219049_ok]
  decide +kernel
def t205466 : CertTree := (.conflictDup 4 6 7 9)
theorem t205466_ok : checkTreeNode 11 72 13 [5,6,0,1,3,12,10,8,7,2] [] [] t205466 = true := by
  decide +kernel
def t205465 : CertTree := (.conflictDup 0 5 6 10)
theorem t205465_ok : checkTreeNode 11 72 13 [5,6,12,1,3,0,10,8,7,2] [] [] t205465 = true := by
  decide +kernel
def t205464 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205464_ok : checkTreeNode 11 72 13 [5,6,0,1,3,0,10,8,7,2] [12] [] t205464 = true := by
  decide +kernel
def t205463 : CertTree := (.advance 4 6 t219047)
theorem t205463_ok : checkTreeNode 11 72 13 [5,6,0,1,3,10,12,8,7,2] [] [] t205463 = true := by
  dsimp only [t205463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219047_ok]
  decide +kernel
def t205462 : CertTree := (.conflictDup 2 4 4 6)
theorem t205462_ok : checkTreeNode 11 72 13 [5,6,12,1,3,10,0,8,7,2] [] [] t205462 = true := by
  decide +kernel
def t205461 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205461_ok : checkTreeNode 11 72 13 [5,6,0,1,3,10,0,8,7,2] [12] [] t205461 = true := by
  decide +kernel
def t205460 : CertTree := (.branch false t219045 [(2,t219046)])
theorem t205460_ok : checkTreeNode 11 72 13 [5,6,0,1,3,12,8,10,7,2] [] [] t205460 = true := by
  dsimp only [t205460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219045_ok,t219046_ok]
  decide +kernel
def t205459 : CertTree := (.conflictDup 1 4 7 10)
theorem t205459_ok : checkTreeNode 11 72 13 [5,6,12,1,3,0,8,10,7,2] [] [] t205459 = true := by
  decide +kernel
def t205458 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205458_ok : checkTreeNode 11 72 13 [5,6,0,1,3,0,8,10,7,2] [12] [] t205458 = true := by
  decide +kernel
def t205457 : CertTree := (.conflictDup 4 6 7 9)
theorem t205457_ok : checkTreeNode 11 72 13 [5,6,0,1,3,12,9,7,8,2] [] [] t205457 = true := by
  decide +kernel
def t205456 : CertTree := (.conflictDup 0 4 6 9)
theorem t205456_ok : checkTreeNode 11 72 13 [5,6,12,1,3,0,9,7,8,2] [] [] t205456 = true := by
  decide +kernel
def t205455 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205455_ok : checkTreeNode 11 72 13 [5,6,0,1,3,0,9,7,8,2] [12] [] t205455 = true := by
  decide +kernel
def t180462 : CertTree := (.branch false t205472 [(2,t205473),(5,t205474)])
theorem t180462_ok : checkTreeNode 11 72 12 [6,5,0,1,3,0,10,8,7,2] [] [] t180462 = true := by
  dsimp only [t180462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205472_ok,t205473_ok,t205474_ok]
  decide +kernel
def t180461 : CertTree := (.branch false t205469 [(2,t205470),(6,t205471)])
theorem t180461_ok : checkTreeNode 11 72 12 [6,5,0,1,3,10,0,8,7,2] [] [] t180461 = true := by
  dsimp only [t180461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205469_ok,t205470_ok,t205471_ok]
  decide +kernel
def t180460 : CertTree := (.conflictDup 3 6 7 10)
theorem t180460_ok : checkTreeNode 11 72 12 [5,9,0,1,3,11,10,7,6,2] [] [] t180460 = true := by
  decide +kernel
def t180459 : CertTree := (.conflictDup 2 5 7 10)
theorem t180459_ok : checkTreeNode 11 72 12 [5,9,11,1,3,0,10,7,6,2] [] [] t180459 = true := by
  decide +kernel
def t180458 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180458_ok : checkTreeNode 11 72 12 [5,9,0,1,3,0,10,7,6,2] [11] [] t180458 = true := by
  decide +kernel
def t180457 : CertTree := (.conflictDup 3 6 7 9)
theorem t180457_ok : checkTreeNode 11 72 12 [5,7,0,1,3,11,10,9,6,2] [] [] t180457 = true := by
  decide +kernel
def t180456 : CertTree := (.conflictDup 2 5 7 9)
theorem t180456_ok : checkTreeNode 11 72 12 [5,7,11,1,3,0,10,9,6,2] [] [] t180456 = true := by
  decide +kernel
def t180455 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180455_ok : checkTreeNode 11 72 12 [5,7,0,1,3,0,10,9,6,2] [11] [] t180455 = true := by
  decide +kernel
def t180454 : CertTree := (.advance 0 2 t205468)
theorem t180454_ok : checkTreeNode 11 72 12 [5,7,0,1,3,10,11,9,6,2] [] [] t180454 = true := by
  dsimp only [t180454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205468_ok]
  decide +kernel
def t180453 : CertTree := (.conflictDup 2 5 7 9)
theorem t180453_ok : checkTreeNode 11 72 12 [5,7,11,1,3,10,0,9,6,2] [] [] t180453 = true := by
  decide +kernel
def t180452 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180452_ok : checkTreeNode 11 72 12 [5,7,0,1,3,10,0,9,6,2] [11] [] t180452 = true := by
  decide +kernel
def t180451 : CertTree := (.advance 0 2 t205467)
theorem t180451_ok : checkTreeNode 11 72 12 [5,7,0,1,3,11,9,10,6,2] [] [] t180451 = true := by
  dsimp only [t180451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205467_ok]
  decide +kernel
def t180450 : CertTree := (.conflictDup 1 3 7 10)
theorem t180450_ok : checkTreeNode 11 72 12 [5,7,11,1,3,0,9,10,6,2] [] [] t180450 = true := by
  decide +kernel
def t180449 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180449_ok : checkTreeNode 11 72 12 [5,7,0,1,3,0,9,10,6,2] [11] [] t180449 = true := by
  decide +kernel
def t180448 : CertTree := (.conflictDup 5 7 7 10)
theorem t180448_ok : checkTreeNode 11 72 12 [5,7,0,1,3,10,9,11,6,2] [] [] t180448 = true := by
  decide +kernel
def t180447 : CertTree := (.conflictDup 1 4 5 7)
theorem t180447_ok : checkTreeNode 11 72 12 [5,7,11,1,3,10,9,0,6,2] [] [] t180447 = true := by
  decide +kernel
def t180446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180446_ok : checkTreeNode 11 72 12 [5,7,0,1,3,10,9,0,6,2] [11] [] t180446 = true := by
  decide +kernel
def t180445 : CertTree := (.branch false t205464 [(2,t205465),(5,t205466)])
theorem t180445_ok : checkTreeNode 11 72 12 [5,6,0,1,3,0,10,8,7,2] [] [] t180445 = true := by
  dsimp only [t180445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205464_ok,t205465_ok,t205466_ok]
  decide +kernel
def t180444 : CertTree := (.branch false t205461 [(2,t205462),(6,t205463)])
theorem t180444_ok : checkTreeNode 11 72 12 [5,6,0,1,3,10,0,8,7,2] [] [] t180444 = true := by
  dsimp only [t180444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205461_ok,t205462_ok,t205463_ok]
  decide +kernel
def t180443 : CertTree := (.branch false t205458 [(2,t205459),(5,t205460)])
theorem t180443_ok : checkTreeNode 11 72 12 [5,6,0,1,3,0,8,10,7,2] [] [] t180443 = true := by
  dsimp only [t180443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205458_ok,t205459_ok,t205460_ok]
  decide +kernel
def t180442 : CertTree := (.branch false t205455 [(2,t205456),(5,t205457)])
theorem t180442_ok : checkTreeNode 11 72 12 [5,6,0,1,3,0,9,7,8,2] [] [] t180442 = true := by
  dsimp only [t180442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205455_ok,t205456_ok,t205457_ok]
  decide +kernel
def t146785 : CertTree := (.advance 0 2 t180462)
theorem t146785_ok : checkTreeNode 11 72 11 [6,5,0,1,3,0,10,8,7,2] [] [] t146785 = true := by
  dsimp only [t146785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180462_ok]
  decide +kernel
def t146784 : CertTree := (.advance 0 2 t180461)
theorem t146784_ok : checkTreeNode 11 72 11 [6,5,0,1,3,10,0,8,7,2] [] [] t146784 = true := by
  dsimp only [t146784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180461_ok]
  decide +kernel
def t146783 : CertTree := (.conflictDup 1 3 7 9)
theorem t146783_ok : checkTreeNode 11 72 11 [6,5,10,1,3,0,0,8,7,2] [] [] t146783 = true := by
  decide +kernel
def t146782 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146782_ok : checkTreeNode 11 72 11 [6,5,0,1,3,0,0,8,7,2] [10] [] t146782 = true := by
  decide +kernel
def t146781 : CertTree := (.conflictDup 4 6 7 9)
theorem t146781_ok : checkTreeNode 11 72 11 [5,0,0,1,3,10,9,7,6,2] [] [] t146781 = true := by
  decide +kernel
def t146780 : CertTree := (.dual 9998 [(714,p 0x548314398818c3162882),(2143,p 0x18c60a1082)] [])
theorem t146780_ok : checkTreeNode 11 72 11 [5,0,10,1,3,0,9,7,6,2] [] [] t146780 = true := by
  decide +kernel
def t146779 : CertTree := (.conflictDup 0 2 7 10)
theorem t146779_ok : checkTreeNode 11 72 11 [5,10,0,1,3,0,9,7,6,2] [] [] t146779 = true := by
  decide +kernel
def t146778 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146778_ok : checkTreeNode 11 72 11 [5,0,0,1,3,0,9,7,6,2] [10] [] t146778 = true := by
  decide +kernel
def t146777 : CertTree := (.branch false t180458 [(2,t180459),(5,t180460)])
theorem t146777_ok : checkTreeNode 11 72 11 [5,9,0,1,3,0,10,7,6,2] [] [] t146777 = true := by
  dsimp only [t146777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180458_ok,t180459_ok,t180460_ok]
  decide +kernel
def t146776 : CertTree := (.conflictDup 4 6 7 9)
theorem t146776_ok : checkTreeNode 11 72 11 [5,9,0,1,3,10,0,7,6,2] [] [] t146776 = true := by
  decide +kernel
def t146775 : CertTree := (.conflictDup 0 2 2 5)
theorem t146775_ok : checkTreeNode 11 72 11 [5,9,10,1,3,0,0,7,6,2] [] [] t146775 = true := by
  decide +kernel
def t146774 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146774_ok : checkTreeNode 11 72 11 [5,9,0,1,3,0,0,7,6,2] [10] [] t146774 = true := by
  decide +kernel
def t146773 : CertTree := (.branch false t180455 [(2,t180456),(5,t180457)])
theorem t146773_ok : checkTreeNode 11 72 11 [5,7,0,1,3,0,10,9,6,2] [] [] t146773 = true := by
  dsimp only [t146773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180455_ok,t180456_ok,t180457_ok]
  decide +kernel
def t146772 : CertTree := (.branch false t180452 [(2,t180453),(6,t180454)])
theorem t146772_ok : checkTreeNode 11 72 11 [5,7,0,1,3,10,0,9,6,2] [] [] t146772 = true := by
  dsimp only [t146772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180452_ok,t180453_ok,t180454_ok]
  decide +kernel
def t146771 : CertTree := (.conflictDup 1 3 7 10)
theorem t146771_ok : checkTreeNode 11 72 11 [5,7,10,1,3,0,0,9,6,2] [] [] t146771 = true := by
  decide +kernel
def t146770 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146770_ok : checkTreeNode 11 72 11 [5,7,0,1,3,0,0,9,6,2] [10] [] t146770 = true := by
  decide +kernel
def t146769 : CertTree := (.branch false t180449 [(2,t180450),(5,t180451)])
theorem t146769_ok : checkTreeNode 11 72 11 [5,7,0,1,3,0,9,10,6,2] [] [] t146769 = true := by
  dsimp only [t146769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180449_ok,t180450_ok,t180451_ok]
  decide +kernel
def t146768 : CertTree := (.branch false t180446 [(2,t180447),(7,t180448)])
theorem t146768_ok : checkTreeNode 11 72 11 [5,7,0,1,3,10,9,0,6,2] [] [] t146768 = true := by
  dsimp only [t146768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180446_ok,t180447_ok,t180448_ok]
  decide +kernel
def t146767 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146767_ok : checkTreeNode 11 72 11 [5,7,10,1,3,0,9,0,6,2] [] [] t146767 = true := by
  decide +kernel
def t146766 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146766_ok : checkTreeNode 11 72 11 [5,7,0,1,3,0,9,0,6,2] [10] [] t146766 = true := by
  decide +kernel
def t146765 : CertTree := (.advance 0 2 t180445)
theorem t146765_ok : checkTreeNode 11 72 11 [5,6,0,1,3,0,10,8,7,2] [] [] t146765 = true := by
  dsimp only [t146765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180445_ok]
  decide +kernel
def t146764 : CertTree := (.advance 0 2 t180444)
theorem t146764_ok : checkTreeNode 11 72 11 [5,6,0,1,3,10,0,8,7,2] [] [] t146764 = true := by
  dsimp only [t146764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180444_ok]
  decide +kernel
def t146763 : CertTree := (.conflictDup 1 4 7 10)
theorem t146763_ok : checkTreeNode 11 72 11 [5,6,10,1,3,0,0,8,7,2] [] [] t146763 = true := by
  decide +kernel
def t146762 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146762_ok : checkTreeNode 11 72 11 [5,6,0,1,3,0,0,8,7,2] [10] [] t146762 = true := by
  decide +kernel
def t146761 : CertTree := (.advance 0 2 t180443)
theorem t146761_ok : checkTreeNode 11 72 11 [5,6,0,1,3,0,8,10,7,2] [] [] t146761 = true := by
  dsimp only [t146761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180443_ok]
  decide +kernel
def t146760 : CertTree := (.dual 10 [(1,p 0x152907108308414420834518828c2),(1,p 0x4210)] [])
theorem t146760_ok : checkTreeNode 11 72 11 [5,6,0,1,3,10,8,0,7,2] [] [] t146760 = true := by
  decide +kernel
def t146759 : CertTree := (.conflictDup 0 2 2 4)
theorem t146759_ok : checkTreeNode 11 72 11 [5,6,10,1,3,0,8,0,7,2] [] [] t146759 = true := by
  decide +kernel
def t146758 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146758_ok : checkTreeNode 11 72 11 [5,6,0,1,3,0,8,0,7,2] [10] [] t146758 = true := by
  decide +kernel
def t146757 : CertTree := (.advance 0 2 t180442)
theorem t146757_ok : checkTreeNode 11 72 11 [5,6,0,1,3,0,9,7,8,2] [] [] t146757 = true := by
  dsimp only [t146757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180442_ok]
  decide +kernel
def t107577 : CertTree := (.conflictDup 0 2 7 9)
theorem t107577_ok : checkTreeNode 11 72 10 [6,8,0,1,3,0,0,9,5,2] [] [] t107577 = true := by
  decide +kernel
def t107576 : CertTree := (.dual 42 [(1,p 0x2a520e54a31451883c618828c2),(3,p 0x2a520e447314398834518828c2)] [])
theorem t107576_ok : checkTreeNode 11 72 10 [6,8,0,1,3,0,9,0,5,2] [] [] t107576 = true := by
  decide +kernel
def t107575 : CertTree := (.dual 10004 [(423,p 0x2aa94730a39451c83c618830c2),(281,p 0x2aa90730739439c834518828c2),(564,p 0x54739c28c6)] [])
theorem t107575_ok : checkTreeNode 11 72 10 [6,8,0,1,3,9,0,0,5,2] [] [] t107575 = true := by
  decide +kernel
def t107574 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t107574_ok : checkTreeNode 11 72 10 [6,8,9,1,3,0,0,0,5,2] [] [] t107574 = true := by
  decide +kernel
def t107573 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107573_ok : checkTreeNode 11 72 10 [6,8,0,1,3,0,0,0,5,2] [9] [] t107573 = true := by
  decide +kernel
def t107572 : CertTree := (.branch false t146782 [(2,t146783),(5,t146784),(6,t146785)])
theorem t107572_ok : checkTreeNode 11 72 10 [6,5,0,1,3,0,0,8,7,2] [] [] t107572 = true := by
  dsimp only [t107572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146782_ok,t146783_ok,t146784_ok,t146785_ok]
  decide +kernel
def t107571 : CertTree := (.branch false t146778 [(1,t146779),(2,t146780),(5,t146781)])
theorem t107571_ok : checkTreeNode 11 72 10 [5,0,0,1,3,0,9,7,6,2] [] [] t107571 = true := by
  dsimp only [t107571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146778_ok,t146779_ok,t146780_ok,t146781_ok]
  decide +kernel
def t107570 : CertTree := (.conflictDup 3 6 7 9)
theorem t107570_ok : checkTreeNode 11 72 10 [5,0,0,1,3,9,0,7,6,2] [] [] t107570 = true := by
  decide +kernel
def t107569 : CertTree := (.conflictDup 2 5 7 9)
theorem t107569_ok : checkTreeNode 11 72 10 [5,0,9,1,3,0,0,7,6,2] [] [] t107569 = true := by
  decide +kernel
def t107568 : CertTree := (.branch false t146774 [(2,t146775),(5,t146776),(6,t146777)])
theorem t107568_ok : checkTreeNode 11 72 10 [5,9,0,1,3,0,0,7,6,2] [] [] t107568 = true := by
  dsimp only [t107568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146774_ok,t146775_ok,t146776_ok,t146777_ok]
  decide +kernel
def t107567 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t107567_ok : checkTreeNode 11 72 10 [5,0,0,1,3,0,0,7,6,2] [9] [] t107567 = true := by
  decide +kernel
def t107566 : CertTree := (.branch false t146770 [(2,t146771),(5,t146772),(6,t146773)])
theorem t107566_ok : checkTreeNode 11 72 10 [5,7,0,1,3,0,0,9,6,2] [] [] t107566 = true := by
  dsimp only [t107566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146770_ok,t146771_ok,t146772_ok,t146773_ok]
  decide +kernel
def t107565 : CertTree := (.branch false t146766 [(2,t146767),(5,t146768),(7,t146769)])
theorem t107565_ok : checkTreeNode 11 72 10 [5,7,0,1,3,0,9,0,6,2] [] [] t107565 = true := by
  dsimp only [t107565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146766_ok,t146767_ok,t146768_ok,t146769_ok]
  decide +kernel
def t107564 : CertTree := (.conflictDup 0 2 4 6)
theorem t107564_ok : checkTreeNode 11 72 10 [5,7,0,1,3,9,0,0,6,2] [] [] t107564 = true := by
  decide +kernel
def t107563 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t107563_ok : checkTreeNode 11 72 10 [5,7,9,1,3,0,0,0,6,2] [] [] t107563 = true := by
  decide +kernel
def t107562 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107562_ok : checkTreeNode 11 72 10 [5,7,0,1,3,0,0,0,6,2] [9] [] t107562 = true := by
  decide +kernel
def t107561 : CertTree := (.branch false t146762 [(2,t146763),(5,t146764),(6,t146765)])
theorem t107561_ok : checkTreeNode 11 72 10 [5,6,0,1,3,0,0,8,7,2] [] [] t107561 = true := by
  dsimp only [t107561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146762_ok,t146763_ok,t146764_ok,t146765_ok]
  decide +kernel
def t107560 : CertTree := (.branch false t146758 [(2,t146759),(5,t146760),(7,t146761)])
theorem t107560_ok : checkTreeNode 11 72 10 [5,6,0,1,3,0,8,0,7,2] [] [] t107560 = true := by
  dsimp only [t107560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146758_ok,t146759_ok,t146760_ok,t146761_ok]
  decide +kernel
def t107559 : CertTree := (.advance 8 10 t146757)
theorem t107559_ok : checkTreeNode 11 72 10 [5,6,0,1,3,0,9,7,8,2] [] [] t107559 = true := by
  dsimp only [t107559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146757_ok]
  decide +kernel
def t107558 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t107558_ok : checkTreeNode 11 72 10 [5,6,0,1,3,9,0,7,8,2] [] [] t107558 = true := by
  decide +kernel
def t107557 : CertTree := (.conflictDup 2 4 8 10)
theorem t107557_ok : checkTreeNode 11 72 10 [5,6,9,1,3,0,0,7,8,2] [] [] t107557 = true := by
  decide +kernel
def t107556 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107556_ok : checkTreeNode 11 72 10 [5,6,0,1,3,0,0,7,8,2] [9] [] t107556 = true := by
  decide +kernel
def t68126 : CertTree := (.dual 10000 [(3333,p 0x2268c628631058a1082),(3334,p 0x739c1084)] [])
theorem t68126_ok : checkTreeNode 11 72 9 [6,0,0,1,3,0,0,8,5,2] [] [] t68126 = true := by
  decide +kernel
def t68125 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t68125_ok : checkTreeNode 11 72 9 [6,0,0,1,3,0,8,0,5,2] [] [] t68125 = true := by
  decide +kernel
def t68124 : CertTree := (.dual 137 [(7,p 0x55528e614728a39079a3082),(2,p 0x5511ce60e728739069a2882),(8,p 0x54739c58a1082)] [])
theorem t68124_ok : checkTreeNode 11 72 9 [6,0,0,1,3,8,0,0,5,2] [] [] t68124 = true := by
  decide +kernel
def t68123 : CertTree := (.dual 9999 [(1333,p 0x5553c7314398818c3162082),(667,p 0x153c63181084)] [])
theorem t68123_ok : checkTreeNode 11 72 9 [6,0,8,1,3,0,0,0,5,2] [] [] t68123 = true := by
  decide +kernel
def t68122 : CertTree := (.branch false t107573 [(2,t107574),(5,t107575),(6,t107576),(7,t107577)])
theorem t68122_ok : checkTreeNode 11 72 9 [6,8,0,1,3,0,0,0,5,2] [] [] t68122 = true := by
  dsimp only [t68122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107573_ok,t107574_ok,t107575_ok,t107576_ok,t107577_ok]
  decide +kernel
def t68121 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t68121_ok : checkTreeNode 11 72 9 [6,0,0,1,3,0,0,0,5,2] [8] [] t68121 = true := by
  decide +kernel
def t68120 : CertTree := (.advance 8 10 t107572)
theorem t68120_ok : checkTreeNode 11 72 9 [6,5,0,1,3,0,0,8,7,2] [] [] t68120 = true := by
  dsimp only [t68120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107572_ok]
  decide +kernel
def t68119 : CertTree := (.dual 10 [(1,p 0x2a520e448314418834518828c2),(1,p 0x4210)] [])
theorem t68119_ok : checkTreeNode 11 72 9 [6,5,0,1,3,0,8,0,7,2] [] [] t68119 = true := by
  decide +kernel
def t68118 : CertTree := (.conflictDup 0 2 4 6)
theorem t68118_ok : checkTreeNode 11 72 9 [6,5,0,1,3,8,0,0,7,2] [] [] t68118 = true := by
  decide +kernel
def t68117 : CertTree := (.conflictDup 2 4 8 10)
theorem t68117_ok : checkTreeNode 11 72 9 [6,5,8,1,3,0,0,0,7,2] [] [] t68117 = true := by
  decide +kernel
def t68116 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t68116_ok : checkTreeNode 11 72 9 [6,5,0,1,3,0,0,0,7,2] [8] [] t68116 = true := by
  decide +kernel
def t68115 : CertTree := (.branch false t107567 [(1,t107568),(2,t107569),(5,t107570),(6,t107571)])
theorem t68115_ok : checkTreeNode 11 72 9 [5,0,0,1,3,0,0,7,6,2] [] [] t68115 = true := by
  dsimp only [t68115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107567_ok,t107568_ok,t107569_ok,t107570_ok,t107571_ok]
  decide +kernel
def t68114 : CertTree := (.branch false t107562 [(2,t107563),(5,t107564),(6,t107565),(7,t107566)])
theorem t68114_ok : checkTreeNode 11 72 9 [5,7,0,1,3,0,0,0,6,2] [] [] t68114 = true := by
  dsimp only [t68114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107562_ok,t107563_ok,t107564_ok,t107565_ok,t107566_ok]
  decide +kernel
def t68113 : CertTree := (.dual 9998 [(690,p 0x99062883106962882),(344,p 0x88e62873105962882),(1725,p 0x1084)] [])
theorem t68113_ok : checkTreeNode 11 72 9 [5,0,0,1,3,0,8,6,7,2] [] [] t68113 = true := by
  decide +kernel
def t68112 : CertTree := (.dual 10005 [(417,p 0x1528e614728a39079a3082),(2291,p 0x739c48a1082),(625,p 0x1ce70a1082)] [])
theorem t68112_ok : checkTreeNode 11 72 9 [5,0,0,1,3,8,0,6,7,2] [] [] t68112 = true := by
  decide +kernel
def t68111 : CertTree := (.conflictDup 2 4 8 10)
theorem t68111_ok : checkTreeNode 11 72 9 [5,0,8,1,3,0,0,6,7,2] [] [] t68111 = true := by
  decide +kernel
def t68110 : CertTree := (.conflictDup 0 2 7 9)
theorem t68110_ok : checkTreeNode 11 72 9 [5,8,0,1,3,0,0,6,7,2] [] [] t68110 = true := by
  decide +kernel
def t68109 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t68109_ok : checkTreeNode 11 72 9 [5,0,0,1,3,0,0,6,7,2] [8] [] t68109 = true := by
  decide +kernel
def t68108 : CertTree := (.advance 8 10 t107561)
theorem t68108_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,0,8,7,2] [] [] t68108 = true := by
  dsimp only [t68108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107561_ok]
  decide +kernel
def t68107 : CertTree := (.advance 8 10 t107560)
theorem t68107_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,8,0,7,2] [] [] t68107 = true := by
  dsimp only [t68107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107560_ok]
  decide +kernel
def t68106 : CertTree := (.conflictDup 0 2 4 6)
theorem t68106_ok : checkTreeNode 11 72 9 [5,6,0,1,3,8,0,0,7,2] [] [] t68106 = true := by
  decide +kernel
def t68105 : CertTree := (.conflictDup 2 4 8 10)
theorem t68105_ok : checkTreeNode 11 72 9 [5,6,8,1,3,0,0,0,7,2] [] [] t68105 = true := by
  decide +kernel
def t68104 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t68104_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,0,0,7,2] [8] [] t68104 = true := by
  decide +kernel
def t68103 : CertTree := (.branch false t107556 [(2,t107557),(5,t107558),(6,t107559)])
theorem t68103_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,0,7,8,2] [] [] t68103 = true := by
  dsimp only [t68103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107556_ok,t107557_ok,t107558_ok,t107559_ok]
  decide +kernel
def t68102 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68102_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,8,7,0,2] [] [] t68102 = true := by
  decide +kernel
def t68101 : CertTree := (.conflictDup 0 2 4 6)
theorem t68101_ok : checkTreeNode 11 72 9 [5,6,0,1,3,8,0,7,0,2] [] [] t68101 = true := by
  decide +kernel
def t68100 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68100_ok : checkTreeNode 11 72 9 [5,6,8,1,3,0,0,7,0,2] [] [] t68100 = true := by
  decide +kernel
def t68099 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68099_ok : checkTreeNode 11 72 9 [5,6,0,1,3,0,0,7,0,2] [8] [] t68099 = true := by
  decide +kernel
def t36529 : CertTree := (.branch false t68121 [(1,t68122),(2,t68123),(5,t68124),(6,t68125),(7,t68126)])
theorem t36529_ok : checkTreeNode 11 72 8 [6,0,0,1,3,0,0,0,5,2] [] [] t36529 = true := by
  dsimp only [t36529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68121_ok,t68122_ok,t68123_ok,t68124_ok,t68125_ok,t68126_ok]
  decide +kernel
def t36528 : CertTree := (.branch false t68116 [(2,t68117),(5,t68118),(6,t68119),(7,t68120)])
theorem t36528_ok : checkTreeNode 11 72 8 [6,5,0,1,3,0,0,0,7,2] [] [] t36528 = true := by
  dsimp only [t36528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68116_ok,t68117_ok,t68118_ok,t68119_ok,t68120_ok]
  decide +kernel
def t36527 : CertTree := (.dual 10 [(1,p 0xa949415448314418834518828c2)] [])
theorem t36527_ok : checkTreeNode 11 72 8 [6,5,0,1,3,0,0,7,0,2] [] [] t36527 = true := by
  decide +kernel
def t36526 : CertTree := (.dual 10 [(1,p 0xaaa520e448314418834518828c2),(1,p 0x264210)] [])
theorem t36526_ok : checkTreeNode 11 72 8 [6,5,0,1,3,0,7,0,0,2] [] [] t36526 = true := by
  decide +kernel
def t36525 : CertTree := (.conflictDup 0 2 3 6)
theorem t36525_ok : checkTreeNode 11 72 8 [6,5,0,1,3,7,0,0,0,2] [] [] t36525 = true := by
  decide +kernel
def t36524 : CertTree := (.conflictDup 0 2 2 5)
theorem t36524_ok : checkTreeNode 11 72 8 [6,5,7,1,3,0,0,0,0,2] [] [] t36524 = true := by
  decide +kernel
def t36523 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t36523_ok : checkTreeNode 11 72 8 [6,5,0,1,3,0,0,0,0,2] [7] [] t36523 = true := by
  decide +kernel
def t36522 : CertTree := (.advance 8 10 t68115)
theorem t36522_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,0,7,6,2] [] [] t36522 = true := by
  dsimp only [t36522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68115_ok]
  decide +kernel
def t36521 : CertTree := (.dual 10 [(1,p 0x54a41c89062883106962882),(1,p 0x84201084),(1,p 0x1084)] [])
theorem t36521_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,7,0,6,2] [] [] t36521 = true := by
  decide +kernel
def t36520 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t36520_ok : checkTreeNode 11 72 8 [5,0,0,1,3,7,0,0,6,2] [] [] t36520 = true := by
  decide +kernel
def t36519 : CertTree := (.conflictDup 2 4 8 10)
theorem t36519_ok : checkTreeNode 11 72 8 [5,0,7,1,3,0,0,0,6,2] [] [] t36519 = true := by
  decide +kernel
def t36518 : CertTree := (.advance 8 10 t68114)
theorem t36518_ok : checkTreeNode 11 72 8 [5,7,0,1,3,0,0,0,6,2] [] [] t36518 = true := by
  dsimp only [t36518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68114_ok]
  decide +kernel
def t36517 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36517_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,0,0,6,2] [7] [] t36517 = true := by
  decide +kernel
def t36516 : CertTree := (.branch false t68109 [(1,t68110),(2,t68111),(5,t68112),(6,t68113)])
theorem t36516_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,0,6,7,2] [] [] t36516 = true := by
  dsimp only [t36516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68109_ok,t68110_ok,t68111_ok,t68112_ok,t68113_ok]
  decide +kernel
def t36515 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x25290a1082)] [])
theorem t36515_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,7,6,0,2] [] [] t36515 = true := by
  decide +kernel
def t36514 : CertTree := (.dual 10004 [(290,p 0xa94941528e614728a39079a3082),(435,p 0xa94941520e610728839069a2882),(724,p 0xa92940739c48a1082),(870,p 0x29290a1082)] [])
theorem t36514_ok : checkTreeNode 11 72 8 [5,0,0,1,3,7,0,6,0,2] [] [] t36514 = true := by
  decide +kernel
def t36513 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t36513_ok : checkTreeNode 11 72 8 [5,0,7,1,3,0,0,6,0,2] [] [] t36513 = true := by
  decide +kernel
def t36512 : CertTree := (.dual 10 [(1,p 0xa949415448314418834518828c2)] [])
theorem t36512_ok : checkTreeNode 11 72 8 [5,7,0,1,3,0,0,6,0,2] [] [] t36512 = true := by
  decide +kernel
def t36511 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t36511_ok : checkTreeNode 11 72 8 [5,0,0,1,3,0,0,6,0,2] [7] [] t36511 = true := by
  decide +kernel
def t36510 : CertTree := (.branch false t68104 [(2,t68105),(5,t68106),(6,t68107),(7,t68108)])
theorem t36510_ok : checkTreeNode 11 72 8 [5,6,0,1,3,0,0,0,7,2] [] [] t36510 = true := by
  dsimp only [t36510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68104_ok,t68105_ok,t68106_ok,t68107_ok,t68108_ok]
  decide +kernel
def t36509 : CertTree := (.branch false t68099 [(2,t68100),(5,t68101),(6,t68102),(8,t68103)])
theorem t36509_ok : checkTreeNode 11 72 8 [5,6,0,1,3,0,0,7,0,2] [] [] t36509 = true := by
  dsimp only [t36509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68099_ok,t68100_ok,t68101_ok,t68102_ok,t68103_ok]
  decide +kernel
def t36508 : CertTree := (.dual 10 [(1,p 0xaaa520e448314418834518828c2),(1,p 0x264210)] [])
theorem t36508_ok : checkTreeNode 11 72 8 [5,6,0,1,3,0,7,0,0,2] [] [] t36508 = true := by
  decide +kernel
def t36507 : CertTree := (.conflictDup 0 2 3 6)
theorem t36507_ok : checkTreeNode 11 72 8 [5,6,0,1,3,7,0,0,0,2] [] [] t36507 = true := by
  decide +kernel
def t36506 : CertTree := (.conflictDup 0 2 2 5)
theorem t36506_ok : checkTreeNode 11 72 8 [5,6,7,1,3,0,0,0,0,2] [] [] t36506 = true := by
  decide +kernel
def t36505 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t36505_ok : checkTreeNode 11 72 8 [5,6,0,1,3,0,0,0,0,2] [7] [] t36505 = true := by
  decide +kernel
def t16952 : CertTree := (.dual 50 [(2,p 0x55524c512620d34b),(1,p 0x5511cc50e620d2cb),(2,p 0x54f1cc50e620b2cb),(8,p 0x143),(17,p 0x3)] [])
theorem t16952_ok : checkTreeNode 11 72 7 [0,0,0,1,3,0,0,6,5,2] [] [] t16952 = true := by
  decide +kernel
def t16951 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t16951_ok : checkTreeNode 11 72 7 [0,0,0,1,3,0,6,0,5,2] [] [] t16951 = true := by
  decide +kernel
def t16950 : CertTree := (.dual 50 [(2,p 0xaaa51cc24e512720d34b),(1,p 0xaaa41cc1ce50e720d2cb),(2,p 0xaaa39cc1ce50e720b2cb),(5,p 0x4210143),(3,p 0x143),(17,p 0x3)] [])
theorem t16950_ok : checkTreeNode 11 72 7 [0,0,0,1,3,6,0,0,5,2] [] [] t16950 = true := by
  decide +kernel
def t16949 : CertTree := (.conflictDup 2 4 8 10)
theorem t16949_ok : checkTreeNode 11 72 7 [0,0,6,1,3,0,0,0,5,2] [] [] t16949 = true := by
  decide +kernel
def t16948 : CertTree := (.dual 10 [(1,p 0xaaa890628831068a310b),(1,p 0x108403)] [])
theorem t16948_ok : checkTreeNode 11 72 7 [0,6,0,1,3,0,0,0,5,2] [] [] t16948 = true := by
  decide +kernel
def t16947 : CertTree := (.advance 8 10 t36529)
theorem t16947_ok : checkTreeNode 11 72 7 [6,0,0,1,3,0,0,0,5,2] [] [] t16947 = true := by
  dsimp only [t16947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36529_ok]
  decide +kernel
def t16946 : CertTree := (.dual 30 [(1,p 0x1555520c50e620d2cb),(2,p 0x155511cc50c620b249),(2,p 0xa9e78c62871c7),(1,p 0x1e318c145),(9,p 0x3)] [])
theorem t16946_ok : checkTreeNode 11 72 7 [0,0,0,1,3,0,0,0,5,2] [6] [] t16946 = true := by
  decide +kernel
def t16945 : CertTree := (.dual 10 [(1,p 0xaaa890628831068a310b),(1,p 0x108403)] [])
theorem t16945_ok : checkTreeNode 11 72 7 [0,5,0,1,3,0,0,0,6,2] [] [] t16945 = true := by
  decide +kernel
def t16944 : CertTree := (.dual 10 [(1,p 0x1529282a890628831068a310b),(4,p 0x129483)] [])
theorem t16944_ok : checkTreeNode 11 72 7 [0,5,0,1,3,0,0,6,0,2] [] [] t16944 = true := by
  decide +kernel
def t16943 : CertTree := (.dual 10004 [(581,p 0x1554a41ca90628731068a310b),(466,p 0x1554a41c88e628731058a310b),(348,p 0x1521080c6305),(582,p 0xa908405),(349,p 0x149485)] [])
theorem t16943_ok : checkTreeNode 11 72 7 [0,5,0,1,3,0,6,0,0,2] [] [] t16943 = true := by
  decide +kernel
def t16942 : CertTree := (.dual 10002 [(370,p 0x1555524e610728839068c310d),(618,p 0x1555520e60e728739058a310b),(308,p 0x2a98e7385),(679,p 0x2a88e7385),(62,p 0xa908405),(617,p 0x9908405),(679,p 0x129485)] [])
theorem t16942_ok : checkTreeNode 11 72 7 [0,5,0,1,3,6,0,0,0,2] [] [] t16942 = true := by
  decide +kernel
def t16941 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t16941_ok : checkTreeNode 11 72 7 [0,5,6,1,3,0,0,0,0,2] [] [] t16941 = true := by
  decide +kernel
def t16940 : CertTree := (.branch false t36523 [(2,t36524),(5,t36525),(6,t36526),(7,t36527),(8,t36528)])
theorem t16940_ok : checkTreeNode 11 72 7 [6,5,0,1,3,0,0,0,0,2] [] [] t16940 = true := by
  dsimp only [t16940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36523_ok,t36524_ok,t36525_ok,t36526_ok,t36527_ok,t36528_ok]
  decide +kernel
def t16939 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t16939_ok : checkTreeNode 11 72 7 [0,5,0,1,3,0,0,0,0,2] [6] [] t16939 = true := by
  decide +kernel
def t16938 : CertTree := (.branch false t36517 [(1,t36518),(2,t36519),(5,t36520),(6,t36521),(7,t36522)])
theorem t16938_ok : checkTreeNode 11 72 7 [5,0,0,1,3,0,0,0,6,2] [] [] t16938 = true := by
  dsimp only [t16938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36517_ok,t36518_ok,t36519_ok,t36520_ok,t36521_ok,t36522_ok]
  decide +kernel
def t16937 : CertTree := (.branch false t36511 [(1,t36512),(2,t36513),(5,t36514),(6,t36515),(8,t36516)])
theorem t16937_ok : checkTreeNode 11 72 7 [5,0,0,1,3,0,0,6,0,2] [] [] t16937 = true := by
  dsimp only [t16937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36511_ok,t36512_ok,t36513_ok,t36514_ok,t36515_ok,t36516_ok]
  decide +kernel
def t16936 : CertTree := (.dual 9 [(1,p 0x1554a41c89062883105962882),(1,p 0x94a41084)] [])
theorem t16936_ok : checkTreeNode 11 72 7 [5,0,0,1,3,0,6,0,0,2] [] [] t16936 = true := by
  decide +kernel
def t16935 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t16935_ok : checkTreeNode 11 72 7 [5,0,0,1,3,6,0,0,0,2] [] [] t16935 = true := by
  decide +kernel
def t16934 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t16934_ok : checkTreeNode 11 72 7 [5,0,6,1,3,0,0,0,0,2] [] [] t16934 = true := by
  decide +kernel
def t16933 : CertTree := (.branch false t36505 [(2,t36506),(5,t36507),(6,t36508),(7,t36509),(8,t36510)])
theorem t16933_ok : checkTreeNode 11 72 7 [5,6,0,1,3,0,0,0,0,2] [] [] t16933 = true := by
  dsimp only [t16933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36505_ok,t36506_ok,t36507_ok,t36508_ok,t36509_ok,t36510_ok]
  decide +kernel
def t16932 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t16932_ok : checkTreeNode 11 72 7 [5,0,0,1,3,0,0,0,0,2] [6] [] t16932 = true := by
  decide +kernel
def t5987 : CertTree := (.branch false t16946 [(0,t16947),(1,t16948),(2,t16949),(5,t16950),(6,t16951),(7,t16952)])
theorem t5987_ok : checkTreeNode 11 72 6 [0,0,0,1,3,0,0,0,5,2] [] [] t5987 = true := by
  dsimp only [t5987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16946_ok,t16947_ok,t16948_ok,t16949_ok,t16950_ok,t16951_ok,t16952_ok]
  decide +kernel
def t5986 : CertTree := (.dual 10000 [(588,p 0x2a525055320c510620d2cb),(294,p 0x2a52505511cc50e620b2cb),(491,p 0x2a525044d18c50c620b145),(196,p 0xa4a439ce143),(1764,p 0x4a52143)] [])
theorem t5986_ok : checkTreeNode 11 72 6 [0,0,0,1,3,0,0,5,0,2] [] [] t5986 = true := by
  decide +kernel
def t5985 : CertTree := (.dual 50 [(2,p 0x2aa94839524c512620d34b),(1,p 0x2aa9483911cc50e620d2cb),(2,p 0x2aa94838f1cc50e620b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t5985_ok : checkTreeNode 11 72 6 [0,0,0,1,3,0,5,0,0,2] [] [] t5985 = true := by
  decide +kernel
def t5984 : CertTree := (.dual 50 [(2,p 0x2aaaa51cc24e512720d34b),(1,p 0x2aaaa41cc1ce50e720d2cb),(2,p 0x2aaaa39cc1ce50e720b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t5984_ok : checkTreeNode 11 72 6 [0,0,0,1,3,5,0,0,0,2] [] [] t5984 = true := by
  decide +kernel
def t5983 : CertTree := (.dual 9999 [(833,p 0x2aaaa98e628631031862c9),(417,p 0x2aaa688c62863103186249),(208,p 0xaaa89e318a249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5983_ok : checkTreeNode 11 72 6 [0,0,5,1,3,0,0,0,0,2] [] [] t5983 = true := by
  decide +kernel
def t5982 : CertTree := (.branch false t16939 [(0,t16940),(2,t16941),(5,t16942),(6,t16943),(7,t16944),(8,t16945)])
theorem t5982_ok : checkTreeNode 11 72 6 [0,5,0,1,3,0,0,0,0,2] [] [] t5982 = true := by
  dsimp only [t5982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16939_ok,t16940_ok,t16941_ok,t16942_ok,t16943_ok,t16944_ok,t16945_ok]
  decide +kernel
def t5981 : CertTree := (.branch false t16932 [(1,t16933),(2,t16934),(5,t16935),(6,t16936),(7,t16937),(8,t16938)])
theorem t5981_ok : checkTreeNode 11 72 6 [5,0,0,1,3,0,0,0,0,2] [] [] t5981 = true := by
  dsimp only [t5981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16932_ok,t16933_ok,t16934_ok,t16935_ok,t16936_ok,t16937_ok,t16938_ok]
  decide +kernel
def t5980 : CertTree := (.dual 30 [(1,p 0x55555520c50e620d2cb),(2,p 0x5555511cc50c620b249),(2,p 0x2aa9e78c62871c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t5980_ok : checkTreeNode 11 72 6 [0,0,0,1,3,0,0,0,0,2] [5] [] t5980 = true := by
  decide +kernel
def t1650 : CertTree := (.branch false t5980 [(0,t5981),(1,t5982),(2,t5983),(5,t5984),(6,t5985),(7,t5986),(8,t5987)])
theorem t1650_ok : checkTreeNode 11 72 5 [0,0,0,1,3,0,0,0,0,2] [] [] t1650 = true := by
  dsimp only [t1650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5980_ok,t5981_ok,t5982_ok,t5983_ok,t5984_ok,t5985_ok,t5986_ok,t5987_ok]
  decide +kernel
def t320 : CertTree := (.dual 30 [(1,p 0x1555555520c51e6962882),(2,p 0x155555511cc51a5922082),(2,p 0x155553cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t320_ok : checkTreeNode 11 72 4 [2,0,0,0,1,0,0,0,0,0] [3] [] t320 = true := by
  decide +kernel
def t315 : CertTree := (.advance 3 5 t1650)
theorem t315_ok : checkTreeNode 11 72 4 [0,0,0,1,3,0,0,0,0,2] [] [] t315 = true := by
  dsimp only [t315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1650_ok]
  decide +kernel
end Pure11L72
