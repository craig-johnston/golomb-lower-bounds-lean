import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211192 : CertTree := (.conflictDup 0 3 6 9)
theorem t211192_ok : checkTreeNode 12 85 19 [1,4,18,12,7,9,6,14,3,8,2] [] [] t211192 = true := by
  decide +kernel
def t211191 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211191_ok : checkTreeNode 12 85 19 [1,4,0,12,7,9,6,14,3,8,2] [18] [] t211191 = true := by
  decide +kernel
def t211071 : CertTree := (.branch false t211191 [(2,t211192)])
theorem t211071_ok : checkTreeNode 12 85 18 [1,4,0,12,7,9,6,14,3,8,2] [] [] t211071 = true := by
  dsimp only [t211071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211191_ok,t211192_ok]
  decide +kernel
def t210723 : CertTree := (.conflictDup 3 6 6 9)
theorem t210723_ok : checkTreeNode 12 85 17 [1,4,0,10,8,7,6,16,3,9,2] [] [] t210723 = true := by
  decide +kernel
def t210722 : CertTree := (.conflictDup 0 3 4 7)
theorem t210722_ok : checkTreeNode 12 85 17 [1,4,16,10,8,7,6,0,3,9,2] [] [] t210722 = true := by
  decide +kernel
def t210721 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210721_ok : checkTreeNode 12 85 17 [1,4,0,10,8,7,6,0,3,9,2] [16] [] t210721 = true := by
  decide +kernel
def t210720 : CertTree := (.advance 7 9 t211071)
theorem t210720_ok : checkTreeNode 12 85 17 [1,4,0,12,7,9,6,14,3,8,2] [] [] t210720 = true := by
  dsimp only [t210720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211071_ok]
  decide +kernel
def t209716 : CertTree := (.conflictDup 0 4 7 11)
theorem t209716_ok : checkTreeNode 12 85 16 [1,4,14,8,13,11,6,15,3,7,2] [] [] t209716 = true := by
  decide +kernel
def t209715 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209715_ok : checkTreeNode 12 85 16 [1,4,14,8,13,11,6,0,3,7,2] [15] [] t209715 = true := by
  decide +kernel
def t209714 : CertTree := (.branch false t210721 [(2,t210722),(7,t210723)])
theorem t209714_ok : checkTreeNode 12 85 16 [1,4,0,10,8,7,6,0,3,9,2] [] [] t209714 = true := by
  dsimp only [t209714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210721_ok,t210722_ok,t210723_ok]
  decide +kernel
def t209713 : CertTree := (.conflictDup 3 5 7 9)
theorem t209713_ok : checkTreeNode 12 85 16 [1,4,0,8,10,7,6,15,3,9,2] [] [] t209713 = true := by
  decide +kernel
def t209712 : CertTree := (.conflictDup 2 4 4 7)
theorem t209712_ok : checkTreeNode 12 85 16 [1,4,15,8,10,7,6,0,3,9,2] [] [] t209712 = true := by
  decide +kernel
def t209711 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209711_ok : checkTreeNode 12 85 16 [1,4,0,8,10,7,6,0,3,9,2] [15] [] t209711 = true := by
  decide +kernel
def t209710 : CertTree := (.advance 4 6 t210720)
theorem t209710_ok : checkTreeNode 12 85 16 [1,4,0,12,7,9,6,14,3,8,2] [] [] t209710 = true := by
  dsimp only [t209710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210720_ok]
  decide +kernel
def t206225 : CertTree := (.conflictDup 5 7 7 9)
theorem t206225_ok : checkTreeNode 12 85 15 [1,4,0,13,8,11,6,14,3,7,2] [] [] t206225 = true := by
  decide +kernel
def t206224 : CertTree := (.conflictDup 0 3 4 6)
theorem t206224_ok : checkTreeNode 12 85 15 [1,4,14,13,8,11,6,0,3,7,2] [] [] t206224 = true := by
  decide +kernel
def t206223 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206223_ok : checkTreeNode 12 85 15 [1,4,0,13,8,11,6,0,3,7,2] [14] [] t206223 = true := by
  decide +kernel
def t206222 : CertTree := (.conflictDup 2 4 7 10)
theorem t206222_ok : checkTreeNode 12 85 15 [1,4,13,11,8,0,6,14,3,7,2] [] [] t206222 = true := by
  decide +kernel
def t206221 : CertTree := (.conflictDup 1 4 4 7)
theorem t206221_ok : checkTreeNode 12 85 15 [1,4,13,11,8,14,6,0,3,7,2] [] [] t206221 = true := by
  decide +kernel
def t206220 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206220_ok : checkTreeNode 12 85 15 [1,4,13,11,8,0,6,0,3,7,2] [14] [] t206220 = true := by
  decide +kernel
def t206219 : CertTree := (.conflictDup 4 6 7 10)
theorem t206219_ok : checkTreeNode 12 85 15 [1,4,0,8,13,11,6,14,3,7,2] [] [] t206219 = true := by
  decide +kernel
def t206218 : CertTree := (.branch false t209715 [(7,t209716)])
theorem t206218_ok : checkTreeNode 12 85 15 [1,4,14,8,13,11,6,0,3,7,2] [] [] t206218 = true := by
  dsimp only [t206218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209715_ok,t209716_ok]
  decide +kernel
def t206217 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206217_ok : checkTreeNode 12 85 15 [1,4,0,8,13,11,6,0,3,7,2] [14] [] t206217 = true := by
  decide +kernel
def t206216 : CertTree := (.conflictDup 0 4 7 11)
theorem t206216_ok : checkTreeNode 12 85 15 [1,4,13,8,11,0,6,14,3,7,2] [] [] t206216 = true := by
  decide +kernel
def t206215 : CertTree := (.conflictDup 1 4 4 6)
theorem t206215_ok : checkTreeNode 12 85 15 [1,4,13,8,11,14,6,0,3,7,2] [] [] t206215 = true := by
  decide +kernel
def t206214 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206214_ok : checkTreeNode 12 85 15 [1,4,13,8,11,0,6,0,3,7,2] [14] [] t206214 = true := by
  decide +kernel
def t206213 : CertTree := (.advance 4 6 t209714)
theorem t206213_ok : checkTreeNode 12 85 15 [1,4,0,10,8,7,6,0,3,9,2] [] [] t206213 = true := by
  dsimp only [t206213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209714_ok]
  decide +kernel
def t206212 : CertTree := (.branch false t209711 [(2,t209712),(7,t209713)])
theorem t206212_ok : checkTreeNode 12 85 15 [1,4,0,8,10,7,6,0,3,9,2] [] [] t206212 = true := by
  dsimp only [t206212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209711_ok,t209712_ok,t209713_ok]
  decide +kernel
def t206211 : CertTree := (.advance 5 7 t209710)
theorem t206211_ok : checkTreeNode 12 85 15 [1,4,0,12,7,9,6,14,3,8,2] [] [] t206211 = true := by
  dsimp only [t206211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209710_ok]
  decide +kernel
def t206210 : CertTree := (.conflictDup 0 3 3 5)
theorem t206210_ok : checkTreeNode 12 85 15 [1,4,14,12,7,9,6,0,3,8,2] [] [] t206210 = true := by
  decide +kernel
def t206209 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206209_ok : checkTreeNode 12 85 15 [1,4,0,12,7,9,6,0,3,8,2] [14] [] t206209 = true := by
  decide +kernel
def t206208 : CertTree := (.conflictDup 4 6 6 9)
theorem t206208_ok : checkTreeNode 12 85 15 [1,4,0,9,7,14,6,12,3,8,2] [] [] t206208 = true := by
  decide +kernel
def t206207 : CertTree := (.conflictDup 2 4 7 10)
theorem t206207_ok : checkTreeNode 12 85 15 [1,4,14,9,7,0,6,12,3,8,2] [] [] t206207 = true := by
  decide +kernel
def t206206 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206206_ok : checkTreeNode 12 85 15 [1,4,0,9,7,0,6,12,3,8,2] [14] [] t206206 = true := by
  decide +kernel
def t206205 : CertTree := (.conflictDup 4 7 7 10)
theorem t206205_ok : checkTreeNode 12 85 15 [1,4,0,9,7,12,6,14,3,8,2] [] [] t206205 = true := by
  decide +kernel
def t206204 : CertTree := (.conflictDup 1 3 5 7)
theorem t206204_ok : checkTreeNode 12 85 15 [1,4,14,9,7,12,6,0,3,8,2] [] [] t206204 = true := by
  decide +kernel
def t206203 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206203_ok : checkTreeNode 12 85 15 [1,4,0,9,7,12,6,0,3,8,2] [14] [] t206203 = true := by
  decide +kernel
def t206202 : CertTree := (.conflictDup 4 7 7 11)
theorem t206202_ok : checkTreeNode 12 85 15 [1,4,0,7,12,9,6,14,3,8,2] [] [] t206202 = true := by
  decide +kernel
def t206201 : CertTree := (.conflictDup 2 4 4 6)
theorem t206201_ok : checkTreeNode 12 85 15 [1,4,14,7,12,9,6,0,3,8,2] [] [] t206201 = true := by
  decide +kernel
def t206200 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206200_ok : checkTreeNode 12 85 15 [1,4,0,7,12,9,6,0,3,8,2] [14] [] t206200 = true := by
  decide +kernel
def t206199 : CertTree := (.conflictDup 0 3 7 9)
theorem t206199_ok : checkTreeNode 12 85 15 [1,4,12,7,0,9,6,14,3,8,2] [] [] t206199 = true := by
  decide +kernel
def t206198 : CertTree := (.conflictDup 1 4 4 6)
theorem t206198_ok : checkTreeNode 12 85 15 [1,4,12,7,14,9,6,0,3,8,2] [] [] t206198 = true := by
  decide +kernel
def t206197 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206197_ok : checkTreeNode 12 85 15 [1,4,12,7,0,9,6,0,3,8,2] [14] [] t206197 = true := by
  decide +kernel
def t206196 : CertTree := (.conflictDup 4 6 7 10)
theorem t206196_ok : checkTreeNode 12 85 15 [1,4,0,7,9,14,6,12,3,8,2] [] [] t206196 = true := by
  decide +kernel
def t206195 : CertTree := (.conflictDup 1 4 7 11)
theorem t206195_ok : checkTreeNode 12 85 15 [1,4,14,7,9,0,6,12,3,8,2] [] [] t206195 = true := by
  decide +kernel
def t206194 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206194_ok : checkTreeNode 12 85 15 [1,4,0,7,9,0,6,12,3,8,2] [14] [] t206194 = true := by
  decide +kernel
def t206193 : CertTree := (.conflictDup 4 7 7 11)
theorem t206193_ok : checkTreeNode 12 85 15 [1,4,0,7,9,12,6,14,3,8,2] [] [] t206193 = true := by
  decide +kernel
def t206192 : CertTree := (.conflictDup 1 3 5 7)
theorem t206192_ok : checkTreeNode 12 85 15 [1,4,14,7,9,12,6,0,3,8,2] [] [] t206192 = true := by
  decide +kernel
def t206191 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206191_ok : checkTreeNode 12 85 15 [1,4,0,7,9,12,6,0,3,8,2] [14] [] t206191 = true := by
  decide +kernel
def t196770 : CertTree := (.conflictDup 4 7 7 11)
theorem t196770_ok : checkTreeNode 12 85 14 [1,4,0,0,8,11,6,13,3,7,2] [] [] t196770 = true := by
  decide +kernel
def t196769 : CertTree := (.branch false t206223 [(2,t206224),(7,t206225)])
theorem t196769_ok : checkTreeNode 12 85 14 [1,4,0,13,8,11,6,0,3,7,2] [] [] t196769 = true := by
  dsimp only [t196769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206223_ok,t206224_ok,t206225_ok]
  decide +kernel
def t196768 : CertTree := (.conflictDup 1 3 5 7)
theorem t196768_ok : checkTreeNode 12 85 14 [1,4,13,0,8,11,6,0,3,7,2] [] [] t196768 = true := by
  decide +kernel
def t196767 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t196767_ok : checkTreeNode 12 85 14 [1,4,0,0,8,11,6,0,3,7,2] [13] [] t196767 = true := by
  decide +kernel
def t196766 : CertTree := (.conflictDup 3 5 6 8)
theorem t196766_ok : checkTreeNode 12 85 14 [1,4,0,11,8,0,6,13,3,7,2] [] [] t196766 = true := by
  decide +kernel
def t196765 : CertTree := (.conflictDup 3 5 5 7)
theorem t196765_ok : checkTreeNode 12 85 14 [1,4,0,11,8,13,6,0,3,7,2] [] [] t196765 = true := by
  decide +kernel
def t196764 : CertTree := (.branch false t206220 [(5,t206221),(7,t206222)])
theorem t196764_ok : checkTreeNode 12 85 14 [1,4,13,11,8,0,6,0,3,7,2] [] [] t196764 = true := by
  dsimp only [t196764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206220_ok,t206221_ok,t206222_ok]
  decide +kernel
def t196763 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196763_ok : checkTreeNode 12 85 14 [1,4,0,11,8,0,6,0,3,7,2] [13] [] t196763 = true := by
  decide +kernel
def t196762 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t196762_ok : checkTreeNode 12 85 14 [1,4,0,8,0,11,6,13,3,7,2] [] [] t196762 = true := by
  decide +kernel
def t196761 : CertTree := (.branch false t206217 [(2,t206218),(7,t206219)])
theorem t196761_ok : checkTreeNode 12 85 14 [1,4,0,8,13,11,6,0,3,7,2] [] [] t196761 = true := by
  dsimp only [t196761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206217_ok,t206218_ok,t206219_ok]
  decide +kernel
def t196760 : CertTree := (.conflictDup 1 3 5 7)
theorem t196760_ok : checkTreeNode 12 85 14 [1,4,13,8,0,11,6,0,3,7,2] [] [] t196760 = true := by
  decide +kernel
def t196759 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196759_ok : checkTreeNode 12 85 14 [1,4,0,8,0,11,6,0,3,7,2] [13] [] t196759 = true := by
  decide +kernel
def t196758 : CertTree := (.conflictDup 3 5 6 8)
theorem t196758_ok : checkTreeNode 12 85 14 [1,4,0,8,11,0,6,13,3,7,2] [] [] t196758 = true := by
  decide +kernel
def t196757 : CertTree := (.conflictDup 3 5 5 7)
theorem t196757_ok : checkTreeNode 12 85 14 [1,4,0,8,11,13,6,0,3,7,2] [] [] t196757 = true := by
  decide +kernel
def t196756 : CertTree := (.branch false t206214 [(5,t206215),(7,t206216)])
theorem t196756_ok : checkTreeNode 12 85 14 [1,4,13,8,11,0,6,0,3,7,2] [] [] t196756 = true := by
  dsimp only [t196756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206214_ok,t206215_ok,t206216_ok]
  decide +kernel
def t196755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196755_ok : checkTreeNode 12 85 14 [1,4,0,8,11,0,6,0,3,7,2] [13] [] t196755 = true := by
  decide +kernel
def t196754 : CertTree := (.advance 8 11 t206213)
theorem t196754_ok : checkTreeNode 12 85 14 [1,4,0,10,8,7,6,0,3,9,2] [] [] t196754 = true := by
  dsimp only [t196754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206213_ok]
  decide +kernel
def t196753 : CertTree := (.advance 8 11 t206212)
theorem t196753_ok : checkTreeNode 12 85 14 [1,4,0,8,10,7,6,0,3,9,2] [] [] t196753 = true := by
  dsimp only [t196753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206212_ok]
  decide +kernel
def t196752 : CertTree := (.branch false t206209 [(2,t206210),(7,t206211)])
theorem t196752_ok : checkTreeNode 12 85 14 [1,4,0,12,7,9,6,0,3,8,2] [] [] t196752 = true := by
  dsimp only [t196752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206209_ok,t206210_ok,t206211_ok]
  decide +kernel
def t196751 : CertTree := (.branch false t206206 [(2,t206207),(5,t206208)])
theorem t196751_ok : checkTreeNode 12 85 14 [1,4,0,9,7,0,6,12,3,8,2] [] [] t196751 = true := by
  dsimp only [t196751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206206_ok,t206207_ok,t206208_ok]
  decide +kernel
def t196750 : CertTree := (.branch false t206203 [(2,t206204),(7,t206205)])
theorem t196750_ok : checkTreeNode 12 85 14 [1,4,0,9,7,12,6,0,3,8,2] [] [] t196750 = true := by
  dsimp only [t196750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206203_ok,t206204_ok,t206205_ok]
  decide +kernel
def t196749 : CertTree := (.conflictDup 3 6 7 10)
theorem t196749_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,6,13,3,9,2] [] [] t196749 = true := by
  decide +kernel
def t196748 : CertTree := (.conflictDup 1 3 4 6)
theorem t196748_ok : checkTreeNode 12 85 14 [1,4,13,8,7,10,6,0,3,9,2] [] [] t196748 = true := by
  decide +kernel
def t196747 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t196747_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,6,0,3,9,2] [13] [] t196747 = true := by
  decide +kernel
def t196746 : CertTree := (.branch false t206200 [(2,t206201),(7,t206202)])
theorem t196746_ok : checkTreeNode 12 85 14 [1,4,0,7,12,9,6,0,3,8,2] [] [] t196746 = true := by
  dsimp only [t196746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206200_ok,t206201_ok,t206202_ok]
  decide +kernel
def t196745 : CertTree := (.branch false t206197 [(4,t206198),(7,t206199)])
theorem t196745_ok : checkTreeNode 12 85 14 [1,4,12,7,0,9,6,0,3,8,2] [] [] t196745 = true := by
  dsimp only [t196745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206197_ok,t206198_ok,t206199_ok]
  decide +kernel
def t196744 : CertTree := (.branch false t206194 [(2,t206195),(5,t206196)])
theorem t196744_ok : checkTreeNode 12 85 14 [1,4,0,7,9,0,6,12,3,8,2] [] [] t196744 = true := by
  dsimp only [t196744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206194_ok,t206195_ok,t206196_ok]
  decide +kernel
def t196743 : CertTree := (.branch false t206191 [(2,t206192),(7,t206193)])
theorem t196743_ok : checkTreeNode 12 85 14 [1,4,0,7,9,12,6,0,3,8,2] [] [] t196743 = true := by
  dsimp only [t196743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206191_ok,t206192_ok,t206193_ok]
  decide +kernel
def t196742 : CertTree := (.conflictDup 3 6 7 10)
theorem t196742_ok : checkTreeNode 12 85 14 [1,4,0,7,8,10,6,13,3,9,2] [] [] t196742 = true := by
  decide +kernel
def t196741 : CertTree := (.conflictDup 1 4 4 7)
theorem t196741_ok : checkTreeNode 12 85 14 [1,4,13,7,8,10,6,0,3,9,2] [] [] t196741 = true := by
  decide +kernel
def t196740 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t196740_ok : checkTreeNode 12 85 14 [1,4,0,7,8,10,6,0,3,9,2] [13] [] t196740 = true := by
  decide +kernel
def t176690 : CertTree := (.branch false t196767 [(2,t196768),(3,t196769),(7,t196770)])
theorem t176690_ok : checkTreeNode 12 85 13 [1,4,0,0,8,11,6,0,3,7,2] [] [] t176690 = true := by
  dsimp only [t176690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196767_ok,t196768_ok,t196769_ok,t196770_ok]
  decide +kernel
def t176689 : CertTree := (.branch false t196763 [(2,t196764),(5,t196765),(7,t196766)])
theorem t176689_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,6,0,3,7,2] [] [] t176689 = true := by
  dsimp only [t176689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196763_ok,t196764_ok,t196765_ok,t196766_ok]
  decide +kernel
def t176688 : CertTree := (.branch false t196759 [(2,t196760),(4,t196761),(7,t196762)])
theorem t176688_ok : checkTreeNode 12 85 13 [1,4,0,8,0,11,6,0,3,7,2] [] [] t176688 = true := by
  dsimp only [t176688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196759_ok,t196760_ok,t196761_ok,t196762_ok]
  decide +kernel
def t176687 : CertTree := (.branch false t196755 [(2,t196756),(5,t196757),(7,t196758)])
theorem t176687_ok : checkTreeNode 12 85 13 [1,4,0,8,11,0,6,0,3,7,2] [] [] t176687 = true := by
  dsimp only [t176687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196755_ok,t196756_ok,t196757_ok,t196758_ok]
  decide +kernel
def t176686 : CertTree := (.advance 5 7 t196754)
theorem t176686_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,6,0,3,9,2] [] [] t176686 = true := by
  dsimp only [t176686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196754_ok]
  decide +kernel
def t176685 : CertTree := (.advance 5 7 t196753)
theorem t176685_ok : checkTreeNode 12 85 13 [1,4,0,8,10,7,6,0,3,9,2] [] [] t176685 = true := by
  dsimp only [t176685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196753_ok]
  decide +kernel
def t176684 : CertTree := (.conflictDup 5 7 7 9)
theorem t176684_ok : checkTreeNode 12 85 13 [1,4,0,0,7,9,6,12,3,8,2] [] [] t176684 = true := by
  decide +kernel
def t176683 : CertTree := (.advance 8 11 t196752)
theorem t176683_ok : checkTreeNode 12 85 13 [1,4,0,12,7,9,6,0,3,8,2] [] [] t176683 = true := by
  dsimp only [t176683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196752_ok]
  decide +kernel
def t176682 : CertTree := (.conflictDup 1 3 4 6)
theorem t176682_ok : checkTreeNode 12 85 13 [1,4,12,0,7,9,6,0,3,8,2] [] [] t176682 = true := by
  decide +kernel
def t176681 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t176681_ok : checkTreeNode 12 85 13 [1,4,0,0,7,9,6,0,3,8,2] [12] [] t176681 = true := by
  decide +kernel
def t176680 : CertTree := (.advance 8 11 t196751)
theorem t176680_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,6,12,3,8,2] [] [] t176680 = true := by
  dsimp only [t176680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196751_ok]
  decide +kernel
def t176679 : CertTree := (.advance 8 11 t196750)
theorem t176679_ok : checkTreeNode 12 85 13 [1,4,0,9,7,12,6,0,3,8,2] [] [] t176679 = true := by
  dsimp only [t176679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196750_ok]
  decide +kernel
def t176678 : CertTree := (.conflictDup 1 3 3 5)
theorem t176678_ok : checkTreeNode 12 85 13 [1,4,12,9,7,0,6,0,3,8,2] [] [] t176678 = true := by
  decide +kernel
def t176677 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176677_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,6,0,3,8,2] [12] [] t176677 = true := by
  decide +kernel
def t176676 : CertTree := (.branch false t196747 [(2,t196748),(7,t196749)])
theorem t176676_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,6,0,3,9,2] [] [] t176676 = true := by
  dsimp only [t176676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196747_ok,t196748_ok,t196749_ok]
  decide +kernel
def t176675 : CertTree := (.conflictDup 5 7 7 9)
theorem t176675_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,6,12,3,8,2] [] [] t176675 = true := by
  decide +kernel
def t176674 : CertTree := (.advance 8 11 t196746)
theorem t176674_ok : checkTreeNode 12 85 13 [1,4,0,7,12,9,6,0,3,8,2] [] [] t176674 = true := by
  dsimp only [t176674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196746_ok]
  decide +kernel
def t176673 : CertTree := (.advance 8 11 t196745)
theorem t176673_ok : checkTreeNode 12 85 13 [1,4,12,7,0,9,6,0,3,8,2] [] [] t176673 = true := by
  dsimp only [t176673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196745_ok]
  decide +kernel
def t176672 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176672_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,6,0,3,8,2] [12] [] t176672 = true := by
  decide +kernel
def t176671 : CertTree := (.advance 8 11 t196744)
theorem t176671_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,6,12,3,8,2] [] [] t176671 = true := by
  dsimp only [t176671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196744_ok]
  decide +kernel
def t176670 : CertTree := (.advance 8 11 t196743)
theorem t176670_ok : checkTreeNode 12 85 13 [1,4,0,7,9,12,6,0,3,8,2] [] [] t176670 = true := by
  dsimp only [t176670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196743_ok]
  decide +kernel
def t176669 : CertTree := (.conflictDup 1 3 3 5)
theorem t176669_ok : checkTreeNode 12 85 13 [1,4,12,7,9,0,6,0,3,8,2] [] [] t176669 = true := by
  decide +kernel
def t176668 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176668_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,6,0,3,8,2] [12] [] t176668 = true := by
  decide +kernel
def t176667 : CertTree := (.branch false t196740 [(2,t196741),(7,t196742)])
theorem t176667_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,6,0,3,9,2] [] [] t176667 = true := by
  dsimp only [t176667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196740_ok,t196741_ok,t196742_ok]
  decide +kernel
def t143466 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t143466_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,6,11,3,7,2] [] [] t143466 = true := by
  decide +kernel
def t143465 : CertTree := (.advance 8 11 t176690)
theorem t143465_ok : checkTreeNode 12 85 12 [1,4,0,0,8,11,6,0,3,7,2] [] [] t143465 = true := by
  dsimp only [t143465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176690_ok]
  decide +kernel
def t143464 : CertTree := (.advance 8 11 t176689)
theorem t143464_ok : checkTreeNode 12 85 12 [1,4,0,11,8,0,6,0,3,7,2] [] [] t143464 = true := by
  dsimp only [t143464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176689_ok]
  decide +kernel
def t143463 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t143463_ok : checkTreeNode 12 85 12 [1,4,11,0,8,0,6,0,3,7,2] [] [] t143463 = true := by
  decide +kernel
def t143462 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t143462_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,6,0,3,7,2] [11] [] t143462 = true := by
  decide +kernel
def t143461 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t143461_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,6,11,3,7,2] [] [] t143461 = true := by
  decide +kernel
def t143460 : CertTree := (.advance 8 11 t176688)
theorem t143460_ok : checkTreeNode 12 85 12 [1,4,0,8,0,11,6,0,3,7,2] [] [] t143460 = true := by
  dsimp only [t143460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176688_ok]
  decide +kernel
def t143459 : CertTree := (.advance 8 11 t176687)
theorem t143459_ok : checkTreeNode 12 85 12 [1,4,0,8,11,0,6,0,3,7,2] [] [] t143459 = true := by
  dsimp only [t143459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176687_ok]
  decide +kernel
def t143458 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t143458_ok : checkTreeNode 12 85 12 [1,4,11,8,0,0,6,0,3,7,2] [] [] t143458 = true := by
  decide +kernel
def t143457 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t143457_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,6,0,3,7,2] [11] [] t143457 = true := by
  decide +kernel
def t143456 : CertTree := (.advance 8 10 t176686)
theorem t143456_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,6,0,3,9,2] [] [] t143456 = true := by
  dsimp only [t143456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176686_ok]
  decide +kernel
def t143455 : CertTree := (.advance 8 10 t176685)
theorem t143455_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,6,0,3,9,2] [] [] t143455 = true := by
  dsimp only [t143455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176685_ok]
  decide +kernel
def t143454 : CertTree := (.branch false t176681 [(2,t176682),(3,t176683),(7,t176684)])
theorem t143454_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,6,0,3,8,2] [] [] t143454 = true := by
  dsimp only [t143454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176681_ok,t176682_ok,t176683_ok,t176684_ok]
  decide +kernel
def t143453 : CertTree := (.branch false t176677 [(2,t176678),(5,t176679),(7,t176680)])
theorem t143453_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,6,0,3,8,2] [] [] t143453 = true := by
  dsimp only [t143453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176677_ok,t176678_ok,t176679_ok,t176680_ok]
  decide +kernel
def t143452 : CertTree := (.advance 8 10 t176676)
theorem t143452_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,6,0,3,9,2] [] [] t143452 = true := by
  dsimp only [t143452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176676_ok]
  decide +kernel
def t143451 : CertTree := (.branch false t176672 [(2,t176673),(4,t176674),(7,t176675)])
theorem t143451_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,6,0,3,8,2] [] [] t143451 = true := by
  dsimp only [t143451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176672_ok,t176673_ok,t176674_ok,t176675_ok]
  decide +kernel
def t143450 : CertTree := (.branch false t176668 [(2,t176669),(5,t176670),(7,t176671)])
theorem t143450_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,6,0,3,8,2] [] [] t143450 = true := by
  dsimp only [t143450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176668_ok,t176669_ok,t176670_ok,t176671_ok]
  decide +kernel
def t143449 : CertTree := (.conflictDup 3 6 7 10)
theorem t143449_ok : checkTreeNode 12 85 12 [1,4,0,7,9,8,6,11,3,10,2] [] [] t143449 = true := by
  decide +kernel
def t143448 : CertTree := (.conflictDup 1 3 8 11)
theorem t143448_ok : checkTreeNode 12 85 12 [1,4,11,7,9,8,6,0,3,10,2] [] [] t143448 = true := by
  decide +kernel
def t143447 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t143447_ok : checkTreeNode 12 85 12 [1,4,0,7,9,8,6,0,3,10,2] [11] [] t143447 = true := by
  decide +kernel
def t143446 : CertTree := (.advance 8 10 t176667)
theorem t143446_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,6,0,3,9,2] [] [] t143446 = true := by
  dsimp only [t143446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176667_ok]
  decide +kernel
def t104292 : CertTree := (.branch false t143462 [(2,t143463),(3,t143464),(5,t143465),(7,t143466)])
theorem t104292_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,6,0,3,7,2] [] [] t104292 = true := by
  dsimp only [t104292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143462_ok,t143463_ok,t143464_ok,t143465_ok,t143466_ok]
  decide +kernel
def t104291 : CertTree := (.branch false t143457 [(2,t143458),(4,t143459),(5,t143460),(7,t143461)])
theorem t104291_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,6,0,3,7,2] [] [] t104291 = true := by
  dsimp only [t104291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143457_ok,t143458_ok,t143459_ok,t143460_ok,t143461_ok]
  decide +kernel
def t104290 : CertTree := (.conflictDup 5 7 7 9)
theorem t104290_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,6,10,3,9,2] [] [] t104290 = true := by
  decide +kernel
def t104289 : CertTree := (.advance 9 11 t143456)
theorem t104289_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,6,0,3,9,2] [] [] t104289 = true := by
  dsimp only [t104289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143456_ok]
  decide +kernel
def t104288 : CertTree := (.conflictDup 1 3 8 11)
theorem t104288_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,6,0,3,9,2] [] [] t104288 = true := by
  decide +kernel
def t104287 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t104287_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,6,0,3,9,2] [10] [] t104287 = true := by
  decide +kernel
def t104286 : CertTree := (.conflictDup 4 6 8 11)
theorem t104286_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,0,3,10,2] [] [] t104286 = true := by
  decide +kernel
def t104285 : CertTree := (.conflictDup 5 7 7 9)
theorem t104285_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,10,3,0,2] [] [] t104285 = true := by
  decide +kernel
def t104284 : CertTree := (.conflictDup 0 3 4 6)
theorem t104284_ok : checkTreeNode 12 85 11 [1,4,10,9,8,7,6,0,3,0,2] [] [] t104284 = true := by
  decide +kernel
def t104283 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104283_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,0,3,0,2] [10] [] t104283 = true := by
  decide +kernel
def t104282 : CertTree := (.conflictDup 5 7 7 9)
theorem t104282_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,10,3,9,2] [] [] t104282 = true := by
  decide +kernel
def t104281 : CertTree := (.advance 9 11 t143455)
theorem t104281_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,6,0,3,9,2] [] [] t104281 = true := by
  dsimp only [t104281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143455_ok]
  decide +kernel
def t104280 : CertTree := (.conflictDup 1 3 8 11)
theorem t104280_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,6,0,3,9,2] [] [] t104280 = true := by
  decide +kernel
def t104279 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104279_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,0,3,9,2] [10] [] t104279 = true := by
  decide +kernel
def t104278 : CertTree := (.conflictDup 5 7 8 10)
theorem t104278_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,0,3,10,2] [] [] t104278 = true := by
  decide +kernel
def t104277 : CertTree := (.conflictDup 5 7 7 9)
theorem t104277_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,10,3,0,2] [] [] t104277 = true := by
  decide +kernel
def t104276 : CertTree := (.conflictDup 1 4 4 7)
theorem t104276_ok : checkTreeNode 12 85 11 [1,4,10,8,9,7,6,0,3,0,2] [] [] t104276 = true := by
  decide +kernel
def t104275 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104275_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,0,3,0,2] [10] [] t104275 = true := by
  decide +kernel
def t104274 : CertTree := (.advance 8 10 t143454)
theorem t104274_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,6,0,3,8,2] [] [] t104274 = true := by
  dsimp only [t104274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143454_ok]
  decide +kernel
def t104273 : CertTree := (.advance 8 10 t143453)
theorem t104273_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,6,0,3,8,2] [] [] t104273 = true := by
  dsimp only [t104273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143453_ok]
  decide +kernel
def t104272 : CertTree := (.conflictDup 4 6 8 11)
theorem t104272_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,0,3,10,2] [] [] t104272 = true := by
  decide +kernel
def t104271 : CertTree := (.conflictDup 3 5 6 8)
theorem t104271_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,10,3,0,2] [] [] t104271 = true := by
  decide +kernel
def t104270 : CertTree := (.conflictDup 1 3 5 7)
theorem t104270_ok : checkTreeNode 12 85 11 [1,4,10,9,7,8,6,0,3,0,2] [] [] t104270 = true := by
  decide +kernel
def t104269 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104269_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,0,3,0,2] [10] [] t104269 = true := by
  decide +kernel
def t104268 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t104268_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,6,10,3,9,2] [] [] t104268 = true := by
  decide +kernel
def t104267 : CertTree := (.advance 9 11 t143452)
theorem t104267_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,6,0,3,9,2] [] [] t104267 = true := by
  dsimp only [t104267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143452_ok]
  decide +kernel
def t104266 : CertTree := (.conflictDup 1 3 8 11)
theorem t104266_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,6,0,3,9,2] [] [] t104266 = true := by
  decide +kernel
def t104265 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104265_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,6,0,3,9,2] [10] [] t104265 = true := by
  decide +kernel
def t104264 : CertTree := (.conflictDup 1 3 9 11)
theorem t104264_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,0,3,10,2] [] [] t104264 = true := by
  decide +kernel
def t104263 : CertTree := (.conflictDup 0 3 7 9)
theorem t104263_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,10,3,0,2] [] [] t104263 = true := by
  decide +kernel
def t104262 : CertTree := (.conflictDup 1 4 4 7)
theorem t104262_ok : checkTreeNode 12 85 11 [1,4,8,10,7,9,6,0,3,0,2] [] [] t104262 = true := by
  decide +kernel
def t104261 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104261_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,0,3,0,2] [10] [] t104261 = true := by
  decide +kernel
def t104260 : CertTree := (.advance 8 10 t143451)
theorem t104260_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,6,0,3,8,2] [] [] t104260 = true := by
  dsimp only [t104260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143451_ok]
  decide +kernel
def t104259 : CertTree := (.advance 8 10 t143450)
theorem t104259_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,6,0,3,8,2] [] [] t104259 = true := by
  dsimp only [t104259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143450_ok]
  decide +kernel
def t104258 : CertTree := (.branch false t143447 [(2,t143448),(7,t143449)])
theorem t104258_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,0,3,10,2] [] [] t104258 = true := by
  dsimp only [t104258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143447_ok,t143448_ok,t143449_ok]
  decide +kernel
def t104257 : CertTree := (.conflictDup 3 5 6 8)
theorem t104257_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,10,3,0,2] [] [] t104257 = true := by
  decide +kernel
def t104256 : CertTree := (.conflictDup 1 3 5 7)
theorem t104256_ok : checkTreeNode 12 85 11 [1,4,10,7,9,8,6,0,3,0,2] [] [] t104256 = true := by
  decide +kernel
def t104255 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104255_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,0,3,0,2] [10] [] t104255 = true := by
  decide +kernel
def t104254 : CertTree := (.dual 10003 [(357,p 0x4c831439882c418820c2),(1072,p 0x44731431882c418820c2),(357,p 0x318c)] [])
theorem t104254_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,6,10,3,9,2] [] [] t104254 = true := by
  decide +kernel
def t104253 : CertTree := (.advance 9 11 t143446)
theorem t104253_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,6,0,3,9,2] [] [] t104253 = true := by
  dsimp only [t104253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143446_ok]
  decide +kernel
def t104252 : CertTree := (.conflictDup 1 3 8 11)
theorem t104252_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,6,0,3,9,2] [] [] t104252 = true := by
  decide +kernel
def t104251 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104251_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,6,0,3,9,2] [10] [] t104251 = true := by
  decide +kernel
def t104250 : CertTree := (.conflictDup 0 3 9 11)
theorem t104250_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,0,3,10,2] [] [] t104250 = true := by
  decide +kernel
def t104249 : CertTree := (.dual 20 [(1,p 0x172d4916a40b51c78c41852082902),(3,p 0x172d49162106)] [])
theorem t104249_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,10,3,0,2] [] [] t104249 = true := by
  decide +kernel
def t104248 : CertTree := (.conflictDup 2 4 4 6)
theorem t104248_ok : checkTreeNode 12 85 11 [1,4,7,10,9,8,6,0,3,0,2] [] [] t104248 = true := by
  decide +kernel
def t104247 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104247_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,0,3,0,2] [10] [] t104247 = true := by
  decide +kernel
def t104246 : CertTree := (.conflictDup 0 3 9 11)
theorem t104246_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,0,3,10,2] [] [] t104246 = true := by
  decide +kernel
def t104245 : CertTree := (.dual 20 [(1,p 0x172d4916a40b51c78c41852082902),(3,p 0x172d49162106)] [])
theorem t104245_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,10,3,0,2] [] [] t104245 = true := by
  decide +kernel
def t104244 : CertTree := (.conflictDup 2 4 4 6)
theorem t104244_ok : checkTreeNode 12 85 11 [1,4,7,10,8,9,6,0,3,0,2] [] [] t104244 = true := by
  decide +kernel
def t104243 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104243_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,0,3,0,2] [10] [] t104243 = true := by
  decide +kernel
def t66428 : CertTree := (.advance 8 10 t104292)
theorem t66428_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,6,0,3,7,2] [] [] t66428 = true := by
  dsimp only [t66428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104292_ok]
  decide +kernel
def t66427 : CertTree := (.advance 8 10 t104291)
theorem t66427_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,6,0,3,7,2] [] [] t66427 = true := by
  dsimp only [t66427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104291_ok]
  decide +kernel
def t66426 : CertTree := (.branch false t104287 [(2,t104288),(3,t104289),(7,t104290)])
theorem t66426_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,0,3,9,2] [] [] t66426 = true := by
  dsimp only [t66426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104287_ok,t104288_ok,t104289_ok,t104290_ok]
  decide +kernel
def t66425 : CertTree := (.conflictDup 4 6 6 8)
theorem t66425_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,9,3,0,2] [] [] t66425 = true := by
  decide +kernel
def t66424 : CertTree := (.branch false t104283 [(2,t104284),(7,t104285),(9,t104286)])
theorem t66424_ok : checkTreeNode 12 85 10 [1,4,0,9,8,7,6,0,3,0,2] [] [] t66424 = true := by
  dsimp only [t66424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104283_ok,t104284_ok,t104285_ok,t104286_ok]
  decide +kernel
def t66423 : CertTree := (.conflictDup 1 3 5 7)
theorem t66423_ok : checkTreeNode 12 85 10 [1,4,9,0,8,7,6,0,3,0,2] [] [] t66423 = true := by
  decide +kernel
def t66422 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66422_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,0,3,0,2] [9] [] t66422 = true := by
  decide +kernel
def t66421 : CertTree := (.branch false t104279 [(2,t104280),(4,t104281),(7,t104282)])
theorem t66421_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,0,3,9,2] [] [] t66421 = true := by
  dsimp only [t66421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104279_ok,t104280_ok,t104281_ok,t104282_ok]
  decide +kernel
def t66420 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66420_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,9,3,0,2] [] [] t66420 = true := by
  decide +kernel
def t66419 : CertTree := (.branch false t104275 [(2,t104276),(7,t104277),(9,t104278)])
theorem t66419_ok : checkTreeNode 12 85 10 [1,4,0,8,9,7,6,0,3,0,2] [] [] t66419 = true := by
  dsimp only [t66419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104275_ok,t104276_ok,t104277_ok,t104278_ok]
  decide +kernel
def t66418 : CertTree := (.conflictDup 1 3 5 7)
theorem t66418_ok : checkTreeNode 12 85 10 [1,4,9,8,0,7,6,0,3,0,2] [] [] t66418 = true := by
  decide +kernel
def t66417 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66417_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,0,3,0,2] [9] [] t66417 = true := by
  decide +kernel
def t66416 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t66416_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,9,3,8,2] [] [] t66416 = true := by
  decide +kernel
def t66415 : CertTree := (.advance 9 11 t104274)
theorem t66415_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,6,0,3,8,2] [] [] t66415 = true := by
  dsimp only [t66415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104274_ok]
  decide +kernel
def t66414 : CertTree := (.advance 9 11 t104273)
theorem t66414_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,6,0,3,8,2] [] [] t66414 = true := by
  dsimp only [t66414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104273_ok]
  decide +kernel
def t66413 : CertTree := (.conflictDup 1 3 8 11)
theorem t66413_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,6,0,3,8,2] [] [] t66413 = true := by
  decide +kernel
def t66412 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t66412_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,0,3,8,2] [9] [] t66412 = true := by
  decide +kernel
def t66411 : CertTree := (.conflictDup 5 7 8 11)
theorem t66411_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,0,3,9,2] [] [] t66411 = true := by
  decide +kernel
def t66410 : CertTree := (.conflictDup 4 6 6 8)
theorem t66410_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,9,3,0,2] [] [] t66410 = true := by
  decide +kernel
def t66409 : CertTree := (.branch false t104269 [(2,t104270),(7,t104271),(9,t104272)])
theorem t66409_ok : checkTreeNode 12 85 10 [1,4,0,9,7,8,6,0,3,0,2] [] [] t66409 = true := by
  dsimp only [t66409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104269_ok,t104270_ok,t104271_ok,t104272_ok]
  decide +kernel
def t66408 : CertTree := (.conflictDup 0 3 5 7)
theorem t66408_ok : checkTreeNode 12 85 10 [1,4,9,0,7,8,6,0,3,0,2] [] [] t66408 = true := by
  decide +kernel
def t66407 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66407_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,0,3,0,2] [9] [] t66407 = true := by
  decide +kernel
def t66406 : CertTree := (.branch false t104265 [(2,t104266),(5,t104267),(7,t104268)])
theorem t66406_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,0,3,9,2] [] [] t66406 = true := by
  dsimp only [t66406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104265_ok,t104266_ok,t104267_ok,t104268_ok]
  decide +kernel
def t66405 : CertTree := (.conflictDup 3 5 6 8)
theorem t66405_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,9,3,0,2] [] [] t66405 = true := by
  decide +kernel
def t66404 : CertTree := (.conflictDup 3 5 5 7)
theorem t66404_ok : checkTreeNode 12 85 10 [1,4,0,8,7,9,6,0,3,0,2] [] [] t66404 = true := by
  decide +kernel
def t66403 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66403_ok : checkTreeNode 12 85 10 [1,4,9,8,7,0,6,0,3,0,2] [] [] t66403 = true := by
  decide +kernel
def t66402 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66402_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,0,3,0,2] [9] [] t66402 = true := by
  decide +kernel
def t66401 : CertTree := (.conflictDup 1 3 8 10)
theorem t66401_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,0,3,9,2] [] [] t66401 = true := by
  decide +kernel
def t66400 : CertTree := (.conflictDup 1 3 7 9)
theorem t66400_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,9,3,0,2] [] [] t66400 = true := by
  decide +kernel
def t66399 : CertTree := (.branch false t104261 [(3,t104262),(7,t104263),(9,t104264)])
theorem t66399_ok : checkTreeNode 12 85 10 [1,4,8,0,7,9,6,0,3,0,2] [] [] t66399 = true := by
  dsimp only [t66399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104261_ok,t104262_ok,t104263_ok,t104264_ok]
  decide +kernel
def t66398 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66398_ok : checkTreeNode 12 85 10 [1,4,8,9,7,0,6,0,3,0,2] [] [] t66398 = true := by
  decide +kernel
def t66397 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66397_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,0,3,0,2] [9] [] t66397 = true := by
  decide +kernel
def t66396 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66396_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,9,3,8,2] [] [] t66396 = true := by
  decide +kernel
def t66395 : CertTree := (.advance 9 11 t104260)
theorem t66395_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,6,0,3,8,2] [] [] t66395 = true := by
  dsimp only [t66395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104260_ok]
  decide +kernel
def t66394 : CertTree := (.advance 9 11 t104259)
theorem t66394_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,6,0,3,8,2] [] [] t66394 = true := by
  dsimp only [t66394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104259_ok]
  decide +kernel
def t66393 : CertTree := (.conflictDup 1 3 8 11)
theorem t66393_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,6,0,3,8,2] [] [] t66393 = true := by
  decide +kernel
def t66392 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66392_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,0,3,8,2] [9] [] t66392 = true := by
  decide +kernel
def t66391 : CertTree := (.conflictDup 5 7 8 11)
theorem t66391_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,0,3,9,2] [] [] t66391 = true := by
  decide +kernel
def t66390 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66390_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,9,3,0,2] [] [] t66390 = true := by
  decide +kernel
def t66389 : CertTree := (.branch false t104255 [(2,t104256),(7,t104257),(9,t104258)])
theorem t66389_ok : checkTreeNode 12 85 10 [1,4,0,7,9,8,6,0,3,0,2] [] [] t66389 = true := by
  dsimp only [t66389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104255_ok,t104256_ok,t104257_ok,t104258_ok]
  decide +kernel
def t66388 : CertTree := (.conflictDup 0 3 5 7)
theorem t66388_ok : checkTreeNode 12 85 10 [1,4,9,7,0,8,6,0,3,0,2] [] [] t66388 = true := by
  decide +kernel
def t66387 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66387_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,0,3,0,2] [9] [] t66387 = true := by
  decide +kernel
def t66386 : CertTree := (.branch false t104251 [(2,t104252),(5,t104253),(7,t104254)])
theorem t66386_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,0,3,9,2] [] [] t66386 = true := by
  dsimp only [t66386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104251_ok,t104252_ok,t104253_ok,t104254_ok]
  decide +kernel
def t66385 : CertTree := (.conflictDup 3 5 6 8)
theorem t66385_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,9,3,0,2] [] [] t66385 = true := by
  decide +kernel
def t66384 : CertTree := (.conflictDup 3 5 5 7)
theorem t66384_ok : checkTreeNode 12 85 10 [1,4,0,7,8,9,6,0,3,0,2] [] [] t66384 = true := by
  decide +kernel
def t66383 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66383_ok : checkTreeNode 12 85 10 [1,4,9,7,8,0,6,0,3,0,2] [] [] t66383 = true := by
  decide +kernel
def t66382 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66382_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,0,3,0,2] [9] [] t66382 = true := by
  decide +kernel
def t66381 : CertTree := (.conflictDup 1 3 9 11)
theorem t66381_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,0,3,9,2] [] [] t66381 = true := by
  decide +kernel
def t66380 : CertTree := (.conflictDup 0 3 7 9)
theorem t66380_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,9,3,0,2] [] [] t66380 = true := by
  decide +kernel
def t66379 : CertTree := (.branch false t104247 [(3,t104248),(7,t104249),(9,t104250)])
theorem t66379_ok : checkTreeNode 12 85 10 [1,4,7,0,9,8,6,0,3,0,2] [] [] t66379 = true := by
  dsimp only [t66379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104247_ok,t104248_ok,t104249_ok,t104250_ok]
  decide +kernel
def t66378 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t66378_ok : checkTreeNode 12 85 10 [1,4,7,9,0,8,6,0,3,0,2] [] [] t66378 = true := by
  decide +kernel
def t66377 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66377_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,0,3,0,2] [9] [] t66377 = true := by
  decide +kernel
def t66376 : CertTree := (.conflictDup 1 3 9 11)
theorem t66376_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,0,3,9,2] [] [] t66376 = true := by
  decide +kernel
def t66375 : CertTree := (.conflictDup 0 3 7 9)
theorem t66375_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,9,3,0,2] [] [] t66375 = true := by
  decide +kernel
def t66374 : CertTree := (.branch false t104243 [(3,t104244),(7,t104245),(9,t104246)])
theorem t66374_ok : checkTreeNode 12 85 10 [1,4,7,0,8,9,6,0,3,0,2] [] [] t66374 = true := by
  dsimp only [t66374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104243_ok,t104244_ok,t104245_ok,t104246_ok]
  decide +kernel
def t66373 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66373_ok : checkTreeNode 12 85 10 [1,4,7,9,8,0,6,0,3,0,2] [] [] t66373 = true := by
  decide +kernel
def t66372 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66372_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,0,3,0,2] [9] [] t66372 = true := by
  decide +kernel
def t35645 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t35645_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,6,8,3,7,2] [] [] t35645 = true := by
  decide +kernel
def t35644 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t35644_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,6,0,3,7,2] [] [] t35644 = true := by
  decide +kernel
def t35643 : CertTree := (.advance 9 11 t66428)
theorem t35643_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,6,0,3,7,2] [] [] t35643 = true := by
  dsimp only [t35643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66428_ok]
  decide +kernel
def t35642 : CertTree := (.advance 9 11 t66427)
theorem t35642_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,6,0,3,7,2] [] [] t35642 = true := by
  dsimp only [t35642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66427_ok]
  decide +kernel
def t35641 : CertTree := (.conflictDup 1 3 8 11)
theorem t35641_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,6,0,3,7,2] [] [] t35641 = true := by
  decide +kernel
def t35640 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t35640_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,6,0,3,7,2] [8] [] t35640 = true := by
  decide +kernel
def t35639 : CertTree := (.conflictDup 5 7 8 11)
theorem t35639_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,0,3,8,2] [] [] t35639 = true := by
  decide +kernel
def t35638 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t35638_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,8,3,0,2] [] [] t35638 = true := by
  decide +kernel
def t35637 : CertTree := (.branch false t66422 [(2,t66423),(3,t66424),(7,t66425),(9,t66426)])
theorem t35637_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,6,0,3,0,2] [] [] t35637 = true := by
  dsimp only [t35637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66422_ok,t66423_ok,t66424_ok,t66425_ok,t66426_ok]
  decide +kernel
def t35636 : CertTree := (.branch false t66417 [(2,t66418),(4,t66419),(7,t66420),(9,t66421)])
theorem t35636_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,6,0,3,0,2] [] [] t35636 = true := by
  dsimp only [t35636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66417_ok,t66418_ok,t66419_ok,t66420_ok,t66421_ok]
  decide +kernel
def t35635 : CertTree := (.conflictDup 0 3 5 7)
theorem t35635_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,6,0,3,0,2] [] [] t35635 = true := by
  decide +kernel
def t35634 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t35634_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,0,3,0,2] [8] [] t35634 = true := by
  decide +kernel
def t35633 : CertTree := (.branch false t66412 [(2,t66413),(3,t66414),(5,t66415),(7,t66416)])
theorem t35633_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,0,3,8,2] [] [] t35633 = true := by
  dsimp only [t35633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66412_ok,t66413_ok,t66414_ok,t66415_ok,t66416_ok]
  decide +kernel
def t35632 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35632_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,8,3,0,2] [] [] t35632 = true := by
  decide +kernel
def t35631 : CertTree := (.branch false t66407 [(2,t66408),(3,t66409),(7,t66410),(9,t66411)])
theorem t35631_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,6,0,3,0,2] [] [] t35631 = true := by
  dsimp only [t35631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66407_ok,t66408_ok,t66409_ok,t66410_ok,t66411_ok]
  decide +kernel
def t35630 : CertTree := (.branch false t66402 [(2,t66403),(5,t66404),(7,t66405),(9,t66406)])
theorem t35630_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,6,0,3,0,2] [] [] t35630 = true := by
  dsimp only [t35630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66402_ok,t66403_ok,t66404_ok,t66405_ok,t66406_ok]
  decide +kernel
def t35629 : CertTree := (.branch false t66397 [(3,t66398),(5,t66399),(7,t66400),(9,t66401)])
theorem t35629_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,6,0,3,0,2] [] [] t35629 = true := by
  dsimp only [t35629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66397_ok,t66398_ok,t66399_ok,t66400_ok,t66401_ok]
  decide +kernel
def t35628 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t35628_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,0,3,0,2] [8] [] t35628 = true := by
  decide +kernel
def t35627 : CertTree := (.branch false t66392 [(2,t66393),(4,t66394),(5,t66395),(7,t66396)])
theorem t35627_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,0,3,8,2] [] [] t35627 = true := by
  dsimp only [t35627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66392_ok,t66393_ok,t66394_ok,t66395_ok,t66396_ok]
  decide +kernel
def t35626 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35626_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,8,3,0,2] [] [] t35626 = true := by
  decide +kernel
def t35625 : CertTree := (.branch false t66387 [(2,t66388),(4,t66389),(7,t66390),(9,t66391)])
theorem t35625_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,6,0,3,0,2] [] [] t35625 = true := by
  dsimp only [t35625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66387_ok,t66388_ok,t66389_ok,t66390_ok,t66391_ok]
  decide +kernel
def t35624 : CertTree := (.branch false t66382 [(2,t66383),(5,t66384),(7,t66385),(9,t66386)])
theorem t35624_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,6,0,3,0,2] [] [] t35624 = true := by
  dsimp only [t35624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66382_ok,t66383_ok,t66384_ok,t66385_ok,t66386_ok]
  decide +kernel
def t35623 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35623_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,6,0,3,0,2] [] [] t35623 = true := by
  decide +kernel
def t35622 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t35622_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,0,3,0,2] [8] [] t35622 = true := by
  decide +kernel
def t35621 : CertTree := (.conflictDup 1 3 8 10)
theorem t35621_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,0,3,8,2] [] [] t35621 = true := by
  decide +kernel
def t35620 : CertTree := (.conflictDup 1 3 7 9)
theorem t35620_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,8,3,0,2] [] [] t35620 = true := by
  decide +kernel
def t35619 : CertTree := (.branch false t66377 [(3,t66378),(4,t66379),(7,t66380),(9,t66381)])
theorem t35619_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,6,0,3,0,2] [] [] t35619 = true := by
  dsimp only [t35619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66377_ok,t66378_ok,t66379_ok,t66380_ok,t66381_ok]
  decide +kernel
def t35618 : CertTree := (.branch false t66372 [(3,t66373),(5,t66374),(7,t66375),(9,t66376)])
theorem t35618_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,6,0,3,0,2] [] [] t35618 = true := by
  dsimp only [t35618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66372_ok,t66373_ok,t66374_ok,t66375_ok,t66376_ok]
  decide +kernel
def t35617 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35617_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,6,0,3,0,2] [] [] t35617 = true := by
  decide +kernel
def t35616 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t35616_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,0,3,0,2] [8] [] t35616 = true := by
  decide +kernel
def t17995 : CertTree := (.branch false t35640 [(2,t35641),(3,t35642),(4,t35643),(5,t35644),(7,t35645)])
theorem t17995_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,0,3,7,2] [] [] t17995 = true := by
  dsimp only [t17995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35640_ok,t35641_ok,t35642_ok,t35643_ok,t35644_ok,t35645_ok]
  decide +kernel
def t17994 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17994_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,7,3,0,2] [] [] t17994 = true := by
  decide +kernel
def t17993 : CertTree := (.branch false t35634 [(2,t35635),(3,t35636),(4,t35637),(7,t35638),(9,t35639)])
theorem t17993_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,6,0,3,0,2] [] [] t17993 = true := by
  dsimp only [t17993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35634_ok,t35635_ok,t35636_ok,t35637_ok,t35638_ok,t35639_ok]
  decide +kernel
def t17992 : CertTree := (.branch false t35628 [(2,t35629),(3,t35630),(5,t35631),(7,t35632),(9,t35633)])
theorem t17992_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,6,0,3,0,2] [] [] t17992 = true := by
  dsimp only [t17992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35628_ok,t35629_ok,t35630_ok,t35631_ok,t35632_ok,t35633_ok]
  decide +kernel
def t17991 : CertTree := (.branch false t35622 [(2,t35623),(4,t35624),(5,t35625),(7,t35626),(9,t35627)])
theorem t17991_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,6,0,3,0,2] [] [] t17991 = true := by
  dsimp only [t17991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35622_ok,t35623_ok,t35624_ok,t35625_ok,t35626_ok,t35627_ok]
  decide +kernel
def t17990 : CertTree := (.branch false t35616 [(3,t35617),(4,t35618),(5,t35619),(7,t35620),(9,t35621)])
theorem t17990_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,6,0,3,0,2] [] [] t17990 = true := by
  dsimp only [t17990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35616_ok,t35617_ok,t35618_ok,t35619_ok,t35620_ok,t35621_ok]
  decide +kernel
def t17989 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t17989_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,0,3,0,2] [7] [] t17989 = true := by
  decide +kernel
def t8421 : CertTree := (.branch false t17989 [(2,t17990),(3,t17991),(4,t17992),(5,t17993),(7,t17994),(9,t17995)])
theorem t8421_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,0,3,0,2] [] [] t8421 = true := by
  dsimp only [t8421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17989_ok,t17990_ok,t17991_ok,t17992_ok,t17993_ok,t17994_ok,t17995_ok]
  decide +kernel
end Pure12L85
