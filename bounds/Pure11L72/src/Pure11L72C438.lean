import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230383 : CertTree := (.conflictDup 0 4 6 10)
theorem t230383_ok : checkTreeNode 11 72 19 [1,13,10,6,9,2,18,5,3,4] [] [] t230383 = true := by
  decide +kernel
def t230382 : CertTree := (.dual 1 [] [])
theorem t230382_ok : checkTreeNode 11 72 19 [1,13,10,6,9,2,0,5,3,4] [18] [] t230382 = true := by
  decide +kernel
def t230381 : CertTree := (.conflictDup 3 6 7 10)
theorem t230381_ok : checkTreeNode 11 72 19 [1,9,5,12,11,2,6,18,3,4] [16] [] t230381 = true := by
  decide +kernel
def t230380 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230380_ok : checkTreeNode 11 72 19 [1,9,5,12,11,2,6,0,3,4] [18,16] [] t230380 = true := by
  decide +kernel
def t229921 : CertTree := (.branch false t230382 [(6,t230383)])
theorem t229921_ok : checkTreeNode 11 72 18 [1,13,10,6,9,2,0,5,3,4] [] [] t229921 = true := by
  dsimp only [t229921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230382_ok,t230383_ok]
  decide +kernel
def t229920 : CertTree := (.branch false t230380 [(7,t230381)])
theorem t229920_ok : checkTreeNode 11 72 18 [1,9,5,12,11,2,6,0,3,4] [16] [] t229920 = true := by
  dsimp only [t229920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230380_ok,t230381_ok]
  decide +kernel
def t228701 : CertTree := (.advance 3 6 t229921)
theorem t228701_ok : checkTreeNode 11 72 17 [1,13,10,6,9,2,0,5,3,4] [] [] t228701 = true := by
  dsimp only [t228701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229921_ok]
  decide +kernel
def t228700 : CertTree := (.conflictDup 0 3 6 9)
theorem t228700_ok : checkTreeNode 11 72 17 [1,9,14,6,11,2,16,5,3,4] [15] [] t228700 = true := by
  decide +kernel
def t228699 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228699_ok : checkTreeNode 11 72 17 [1,9,14,6,11,2,0,5,3,4] [16,15] [] t228699 = true := by
  decide +kernel
def t228698 : CertTree := (.conflictDup 3 5 7 10)
theorem t228698_ok : checkTreeNode 11 72 17 [1,9,5,12,11,2,6,16,3,4] [] [] t228698 = true := by
  decide +kernel
def t228697 : CertTree := (.advance 2 4 t229920)
theorem t228697_ok : checkTreeNode 11 72 17 [1,9,5,12,11,2,6,0,3,4] [16] [] t228697 = true := by
  dsimp only [t228697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229920_ok]
  decide +kernel
def t228696 : CertTree := (.conflictDup 2 5 7 10)
theorem t228696_ok : checkTreeNode 11 72 17 [1,9,5,12,6,2,11,16,3,4] [] [] t228696 = true := by
  decide +kernel
def t228695 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228695_ok : checkTreeNode 11 72 17 [1,9,5,12,6,2,11,0,3,4] [16] [] t228695 = true := by
  decide +kernel
def t228694 : CertTree := (.conflictDup 3 5 7 10)
theorem t228694_ok : checkTreeNode 11 72 17 [1,8,5,6,16,2,10,15,3,4] [] [] t228694 = true := by
  decide +kernel
def t228693 : CertTree := (.dual 10000 [(1429,p 0x1a3148),(1428,p 0x1a2948)] [])
theorem t228693_ok : checkTreeNode 11 72 17 [1,8,5,6,0,2,10,15,3,4] [16] [] t228693 = true := by
  decide +kernel
def t228692 : CertTree := (.conflictDup 3 6 7 10)
theorem t228692_ok : checkTreeNode 11 72 17 [1,8,5,6,15,2,10,16,3,4] [] [] t228692 = true := by
  decide +kernel
def t228691 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t228691_ok : checkTreeNode 11 72 17 [1,8,5,6,15,2,10,0,3,4] [16] [] t228691 = true := by
  decide +kernel
def t226229 : CertTree := (.advance 2 4 t228701)
theorem t226229_ok : checkTreeNode 11 72 16 [1,13,10,6,9,2,0,5,3,4] [] [] t226229 = true := by
  dsimp only [t226229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228701_ok]
  decide +kernel
def t226228 : CertTree := (.conflictDup 1 3 6 9)
theorem t226228_ok : checkTreeNode 11 72 16 [1,9,14,6,11,2,15,5,3,4] [] [] t226228 = true := by
  decide +kernel
def t226227 : CertTree := (.branch false t228699 [(6,t228700)])
theorem t226227_ok : checkTreeNode 11 72 16 [1,9,14,6,11,2,0,5,3,4] [15] [] t226227 = true := by
  dsimp only [t226227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228699_ok,t228700_ok]
  decide +kernel
def t226226 : CertTree := (.conflictDup 3 6 6 9)
theorem t226226_ok : checkTreeNode 11 72 16 [1,11,5,14,8,2,15,6,3,4] [] [] t226226 = true := by
  decide +kernel
def t226225 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t226225_ok : checkTreeNode 11 72 16 [1,11,5,14,8,2,0,6,3,4] [15] [] t226225 = true := by
  decide +kernel
def t226224 : CertTree := (.branch false t228697 [(7,t228698)])
theorem t226224_ok : checkTreeNode 11 72 16 [1,9,5,12,11,2,6,0,3,4] [] [] t226224 = true := by
  dsimp only [t226224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228697_ok,t228698_ok]
  decide +kernel
def t226223 : CertTree := (.branch false t228695 [(7,t228696)])
theorem t226223_ok : checkTreeNode 11 72 16 [1,9,5,12,6,2,11,0,3,4] [] [] t226223 = true := by
  dsimp only [t226223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228695_ok,t228696_ok]
  decide +kernel
def t226222 : CertTree := (.branch false t228693 [(4,t228694)])
theorem t226222_ok : checkTreeNode 11 72 16 [1,8,5,6,0,2,10,15,3,4] [] [] t226222 = true := by
  dsimp only [t226222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228693_ok,t228694_ok]
  decide +kernel
def t226221 : CertTree := (.branch false t228691 [(7,t228692)])
theorem t226221_ok : checkTreeNode 11 72 16 [1,8,5,6,15,2,10,0,3,4] [] [] t226221 = true := by
  dsimp only [t226221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228691_ok,t228692_ok]
  decide +kernel
def t226220 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t226220_ok : checkTreeNode 11 72 16 [1,8,5,6,0,2,10,0,3,4] [15] [] t226220 = true := by
  decide +kernel
def t221262 : CertTree := (.advance 3 5 t226229)
theorem t221262_ok : checkTreeNode 11 72 15 [1,13,10,6,9,2,0,5,3,4] [] [] t221262 = true := by
  dsimp only [t221262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226229_ok]
  decide +kernel
def t221261 : CertTree := (.conflictDup 3 6 6 8)
theorem t221261_ok : checkTreeNode 11 72 15 [1,9,0,6,11,2,14,5,3,4] [] [] t221261 = true := by
  decide +kernel
def t221260 : CertTree := (.branch false t226227 [(6,t226228)])
theorem t221260_ok : checkTreeNode 11 72 15 [1,9,14,6,11,2,0,5,3,4] [] [] t221260 = true := by
  dsimp only [t221260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226227_ok,t226228_ok]
  decide +kernel
def t221259 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t221259_ok : checkTreeNode 11 72 15 [1,9,0,6,11,2,0,5,3,4] [14] [] t221259 = true := by
  decide +kernel
def t221258 : CertTree := (.conflictDup 1 3 7 10)
theorem t221258_ok : checkTreeNode 11 72 15 [1,9,12,5,11,2,6,14,3,4] [] [] t221258 = true := by
  decide +kernel
def t221257 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t221257_ok : checkTreeNode 11 72 15 [1,9,12,5,11,2,6,0,3,4] [14] [] t221257 = true := by
  decide +kernel
def t221256 : CertTree := (.conflictDup 1 3 7 10)
theorem t221256_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,0,14,3,4] [] [] t221256 = true := by
  decide +kernel
def t221255 : CertTree := (.conflictDup 0 3 4 7)
theorem t221255_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,14,0,3,4] [] [] t221255 = true := by
  decide +kernel
def t221254 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t221254_ok : checkTreeNode 11 72 15 [1,9,12,5,6,2,0,0,3,4] [14] [] t221254 = true := by
  decide +kernel
def t221253 : CertTree := (.conflictDup 5 7 7 10)
theorem t221253_ok : checkTreeNode 11 72 15 [1,0,6,5,8,2,14,9,3,4] [] [] t221253 = true := by
  decide +kernel
def t221252 : CertTree := (.conflictDup 0 2 3 6)
theorem t221252_ok : checkTreeNode 11 72 15 [1,14,6,5,8,2,0,9,3,4] [] [] t221252 = true := by
  decide +kernel
def t221251 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t221251_ok : checkTreeNode 11 72 15 [1,0,6,5,8,2,0,9,3,4] [14] [] t221251 = true := by
  decide +kernel
def t221250 : CertTree := (.conflictDup 1 3 5 7)
theorem t221250_ok : checkTreeNode 11 72 15 [1,11,5,0,8,2,14,6,3,4] [] [] t221250 = true := by
  decide +kernel
def t221249 : CertTree := (.branch false t226225 [(6,t226226)])
theorem t221249_ok : checkTreeNode 11 72 15 [1,11,5,14,8,2,0,6,3,4] [] [] t221249 = true := by
  dsimp only [t221249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226225_ok,t226226_ok]
  decide +kernel
def t221248 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t221248_ok : checkTreeNode 11 72 15 [1,11,5,0,8,2,0,6,3,4] [14] [] t221248 = true := by
  decide +kernel
def t221247 : CertTree := (.advance 0 3 t226224)
theorem t221247_ok : checkTreeNode 11 72 15 [1,9,5,12,11,2,6,0,3,4] [] [] t221247 = true := by
  dsimp only [t221247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226224_ok]
  decide +kernel
def t221246 : CertTree := (.advance 0 3 t226223)
theorem t221246_ok : checkTreeNode 11 72 15 [1,9,5,12,6,2,11,0,3,4] [] [] t221246 = true := by
  dsimp only [t221246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226223_ok]
  decide +kernel
def t221245 : CertTree := (.branch false t226220 [(4,t226221),(7,t226222)])
theorem t221245_ok : checkTreeNode 11 72 15 [1,8,5,6,0,2,10,0,3,4] [] [] t221245 = true := by
  dsimp only [t221245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226220_ok,t226221_ok,t226222_ok]
  decide +kernel
def t209817 : CertTree := (.conflictDup 2 5 6 10)
theorem t209817_ok : checkTreeNode 11 72 14 [1,0,10,6,9,2,13,5,3,4] [] [] t209817 = true := by
  decide +kernel
def t209816 : CertTree := (.advance 0 2 t221262)
theorem t209816_ok : checkTreeNode 11 72 14 [1,13,10,6,9,2,0,5,3,4] [] [] t209816 = true := by
  dsimp only [t209816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221262_ok]
  decide +kernel
def t209815 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209815_ok : checkTreeNode 11 72 14 [1,0,10,6,9,2,0,5,3,4] [13] [] t209815 = true := by
  decide +kernel
def t209814 : CertTree := (.conflictDup 1 4 6 10)
theorem t209814_ok : checkTreeNode 11 72 14 [1,10,9,6,0,2,13,5,3,4] [] [] t209814 = true := by
  decide +kernel
def t209813 : CertTree := (.conflictDup 2 4 4 6)
theorem t209813_ok : checkTreeNode 11 72 14 [1,10,9,6,13,2,0,5,3,4] [] [] t209813 = true := by
  decide +kernel
def t209812 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209812_ok : checkTreeNode 11 72 14 [1,10,9,6,0,2,0,5,3,4] [13] [] t209812 = true := by
  decide +kernel
def t209811 : CertTree := (.branch false t221259 [(2,t221260),(6,t221261)])
theorem t209811_ok : checkTreeNode 11 72 14 [1,9,0,6,11,2,0,5,3,4] [] [] t209811 = true := by
  dsimp only [t209811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221259_ok,t221260_ok,t221261_ok]
  decide +kernel
def t209810 : CertTree := (.conflictDup 0 3 6 9)
theorem t209810_ok : checkTreeNode 11 72 14 [1,9,11,6,0,2,13,5,3,4] [] [] t209810 = true := by
  decide +kernel
def t209809 : CertTree := (.conflictDup 0 3 3 6)
theorem t209809_ok : checkTreeNode 11 72 14 [1,9,11,6,13,2,0,5,3,4] [] [] t209809 = true := by
  decide +kernel
def t209808 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209808_ok : checkTreeNode 11 72 14 [1,9,11,6,0,2,0,5,3,4] [13] [] t209808 = true := by
  decide +kernel
def t209807 : CertTree := (.conflictDup 2 5 6 10)
theorem t209807_ok : checkTreeNode 11 72 14 [1,0,6,10,9,2,13,5,3,4] [] [] t209807 = true := by
  decide +kernel
def t209806 : CertTree := (.conflictDup 1 3 3 5)
theorem t209806_ok : checkTreeNode 11 72 14 [1,13,6,10,9,2,0,5,3,4] [] [] t209806 = true := by
  decide +kernel
def t209805 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209805_ok : checkTreeNode 11 72 14 [1,0,6,10,9,2,0,5,3,4] [13] [] t209805 = true := by
  decide +kernel
def t209804 : CertTree := (.conflictDup 1 4 6 10)
theorem t209804_ok : checkTreeNode 11 72 14 [1,10,6,9,0,2,13,5,3,4] [] [] t209804 = true := by
  decide +kernel
def t209803 : CertTree := (.conflictDup 2 4 4 6)
theorem t209803_ok : checkTreeNode 11 72 14 [1,10,6,9,13,2,0,5,3,4] [] [] t209803 = true := by
  decide +kernel
def t209802 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209802_ok : checkTreeNode 11 72 14 [1,10,6,9,0,2,0,5,3,4] [13] [] t209802 = true := by
  decide +kernel
def t209801 : CertTree := (.conflictDup 0 4 5 10)
theorem t209801_ok : checkTreeNode 11 72 14 [1,9,6,11,0,2,13,5,3,4] [] [] t209801 = true := by
  decide +kernel
def t209800 : CertTree := (.conflictDup 1 3 4 6)
theorem t209800_ok : checkTreeNode 11 72 14 [1,9,6,11,13,2,0,5,3,4] [] [] t209800 = true := by
  decide +kernel
def t209799 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209799_ok : checkTreeNode 11 72 14 [1,9,6,11,0,2,0,5,3,4] [13] [] t209799 = true := by
  decide +kernel
def t209798 : CertTree := (.branch false t221257 [(7,t221258)])
theorem t209798_ok : checkTreeNode 11 72 14 [1,9,12,5,11,2,6,0,3,4] [] [] t209798 = true := by
  dsimp only [t209798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221257_ok,t221258_ok]
  decide +kernel
def t209797 : CertTree := (.branch false t221254 [(6,t221255),(7,t221256)])
theorem t209797_ok : checkTreeNode 11 72 14 [1,9,12,5,6,2,0,0,3,4] [] [] t209797 = true := by
  dsimp only [t209797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221254_ok,t221255_ok,t221256_ok]
  decide +kernel
def t209796 : CertTree := (.branch false t221251 [(1,t221252),(6,t221253)])
theorem t209796_ok : checkTreeNode 11 72 14 [1,0,6,5,8,2,0,9,3,4] [] [] t209796 = true := by
  dsimp only [t209796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221251_ok,t221252_ok,t221253_ok]
  decide +kernel
def t209795 : CertTree := (.conflictDup 0 4 7 10)
theorem t209795_ok : checkTreeNode 11 72 14 [1,8,6,5,0,2,10,13,3,4] [] [] t209795 = true := by
  decide +kernel
def t209794 : CertTree := (.conflictDup 0 3 4 6)
theorem t209794_ok : checkTreeNode 11 72 14 [1,8,6,5,13,2,10,0,3,4] [] [] t209794 = true := by
  decide +kernel
def t209793 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209793_ok : checkTreeNode 11 72 14 [1,8,6,5,0,2,10,0,3,4] [13] [] t209793 = true := by
  decide +kernel
def t209792 : CertTree := (.branch false t221248 [(3,t221249),(6,t221250)])
theorem t209792_ok : checkTreeNode 11 72 14 [1,11,5,0,8,2,0,6,3,4] [] [] t209792 = true := by
  dsimp only [t209792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221248_ok,t221249_ok,t221250_ok]
  decide +kernel
def t209791 : CertTree := (.advance 1 3 t221247)
theorem t209791_ok : checkTreeNode 11 72 14 [1,9,5,12,11,2,6,0,3,4] [] [] t209791 = true := by
  dsimp only [t209791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221247_ok]
  decide +kernel
def t209790 : CertTree := (.advance 1 3 t221246)
theorem t209790_ok : checkTreeNode 11 72 14 [1,9,5,12,6,2,11,0,3,4] [] [] t209790 = true := by
  dsimp only [t209790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221246_ok]
  decide +kernel
def t209789 : CertTree := (.advance 0 3 t221245)
theorem t209789_ok : checkTreeNode 11 72 14 [1,8,5,6,0,2,10,0,3,4] [] [] t209789 = true := by
  dsimp only [t209789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221245_ok]
  decide +kernel
def t187607 : CertTree := (.branch false t209815 [(1,t209816),(6,t209817)])
theorem t187607_ok : checkTreeNode 11 72 13 [1,0,10,6,9,2,0,5,3,4] [] [] t187607 = true := by
  dsimp only [t187607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209815_ok,t209816_ok,t209817_ok]
  decide +kernel
def t187606 : CertTree := (.branch false t209812 [(4,t209813),(6,t209814)])
theorem t187606_ok : checkTreeNode 11 72 13 [1,10,9,6,0,2,0,5,3,4] [] [] t187606 = true := by
  dsimp only [t187606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209812_ok,t209813_ok,t209814_ok]
  decide +kernel
def t187605 : CertTree := (.advance 4 6 t209811)
theorem t187605_ok : checkTreeNode 11 72 13 [1,9,0,6,11,2,0,5,3,4] [] [] t187605 = true := by
  dsimp only [t187605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209811_ok]
  decide +kernel
def t187604 : CertTree := (.branch false t209808 [(4,t209809),(6,t209810)])
theorem t187604_ok : checkTreeNode 11 72 13 [1,9,11,6,0,2,0,5,3,4] [] [] t187604 = true := by
  dsimp only [t187604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209808_ok,t209809_ok,t209810_ok]
  decide +kernel
def t187603 : CertTree := (.branch false t209805 [(1,t209806),(6,t209807)])
theorem t187603_ok : checkTreeNode 11 72 13 [1,0,6,10,9,2,0,5,3,4] [] [] t187603 = true := by
  dsimp only [t187603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209805_ok,t209806_ok,t209807_ok]
  decide +kernel
def t187602 : CertTree := (.branch false t209802 [(4,t209803),(6,t209804)])
theorem t187602_ok : checkTreeNode 11 72 13 [1,10,6,9,0,2,0,5,3,4] [] [] t187602 = true := by
  dsimp only [t187602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209802_ok,t209803_ok,t209804_ok]
  decide +kernel
def t187601 : CertTree := (.branch false t209799 [(4,t209800),(6,t209801)])
theorem t187601_ok : checkTreeNode 11 72 13 [1,9,6,11,0,2,0,5,3,4] [] [] t187601 = true := by
  dsimp only [t187601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209799_ok,t209800_ok,t209801_ok]
  decide +kernel
def t187600 : CertTree := (.conflictDup 2 4 7 9)
theorem t187600_ok : checkTreeNode 11 72 13 [1,0,10,5,9,2,6,12,3,4] [] [] t187600 = true := by
  decide +kernel
def t187599 : CertTree := (.conflictDup 1 3 3 7)
theorem t187599_ok : checkTreeNode 11 72 13 [1,12,10,5,9,2,6,0,3,4] [] [] t187599 = true := by
  decide +kernel
def t187598 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187598_ok : checkTreeNode 11 72 13 [1,0,10,5,9,2,6,0,3,4] [12] [] t187598 = true := by
  decide +kernel
def t187597 : CertTree := (.conflictDup 1 3 7 10)
theorem t187597_ok : checkTreeNode 11 72 13 [1,10,9,5,0,2,6,12,3,4] [] [] t187597 = true := by
  decide +kernel
def t187596 : CertTree := (.conflictDup 0 3 4 7)
theorem t187596_ok : checkTreeNode 11 72 13 [1,10,9,5,12,2,6,0,3,4] [] [] t187596 = true := by
  decide +kernel
def t187595 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187595_ok : checkTreeNode 11 72 13 [1,10,9,5,0,2,6,0,3,4] [12] [] t187595 = true := by
  decide +kernel
def t187594 : CertTree := (.conflictDup 4 7 7 10)
theorem t187594_ok : checkTreeNode 11 72 13 [1,9,0,5,11,2,6,12,3,4] [] [] t187594 = true := by
  decide +kernel
def t187593 : CertTree := (.advance 4 6 t209798)
theorem t187593_ok : checkTreeNode 11 72 13 [1,9,12,5,11,2,6,0,3,4] [] [] t187593 = true := by
  dsimp only [t187593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209798_ok]
  decide +kernel
def t187592 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t187592_ok : checkTreeNode 11 72 13 [1,9,0,5,11,2,6,0,3,4] [12] [] t187592 = true := by
  decide +kernel
def t187591 : CertTree := (.conflictDup 1 4 6 10)
theorem t187591_ok : checkTreeNode 11 72 13 [1,9,11,5,0,2,6,12,3,4] [] [] t187591 = true := by
  decide +kernel
def t187590 : CertTree := (.conflictDup 1 3 4 7)
theorem t187590_ok : checkTreeNode 11 72 13 [1,9,11,5,12,2,6,0,3,4] [] [] t187590 = true := by
  decide +kernel
def t187589 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187589_ok : checkTreeNode 11 72 13 [1,9,11,5,0,2,6,0,3,4] [12] [] t187589 = true := by
  decide +kernel
def t187588 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t187588_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,0,12,3,4] [] [] t187588 = true := by
  decide +kernel
def t187587 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187587_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,12,0,3,4] [] [] t187587 = true := by
  decide +kernel
def t187586 : CertTree := (.advance 3 6 t209797)
theorem t187586_ok : checkTreeNode 11 72 13 [1,9,12,5,6,2,0,0,3,4] [] [] t187586 = true := by
  dsimp only [t187586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209797_ok]
  decide +kernel
def t187585 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t187585_ok : checkTreeNode 11 72 13 [1,9,0,5,6,2,0,0,3,4] [12] [] t187585 = true := by
  decide +kernel
def t187584 : CertTree := (.advance 3 5 t209796)
theorem t187584_ok : checkTreeNode 11 72 13 [1,0,6,5,8,2,0,9,3,4] [] [] t187584 = true := by
  dsimp only [t187584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209796_ok]
  decide +kernel
def t187583 : CertTree := (.conflictDup 1 3 5 7)
theorem t187583_ok : checkTreeNode 11 72 13 [1,8,6,5,0,2,12,10,3,4] [] [] t187583 = true := by
  decide +kernel
def t187582 : CertTree := (.conflictDup 3 5 7 10)
theorem t187582_ok : checkTreeNode 11 72 13 [1,8,6,5,12,2,0,10,3,4] [] [] t187582 = true := by
  decide +kernel
def t187581 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187581_ok : checkTreeNode 11 72 13 [1,8,6,5,0,2,0,10,3,4] [12] [] t187581 = true := by
  decide +kernel
def t187580 : CertTree := (.branch false t209793 [(4,t209794),(7,t209795)])
theorem t187580_ok : checkTreeNode 11 72 13 [1,8,6,5,0,2,10,0,3,4] [] [] t187580 = true := by
  dsimp only [t187580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209793_ok,t209794_ok,t209795_ok]
  decide +kernel
def t187579 : CertTree := (.conflictDup 3 6 6 9)
theorem t187579_ok : checkTreeNode 11 72 13 [1,0,5,11,8,2,12,6,3,4] [] [] t187579 = true := by
  decide +kernel
def t187578 : CertTree := (.conflictDup 0 2 7 10)
theorem t187578_ok : checkTreeNode 11 72 13 [1,12,5,11,8,2,0,6,3,4] [] [] t187578 = true := by
  decide +kernel
def t187577 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t187577_ok : checkTreeNode 11 72 13 [1,0,5,11,8,2,0,6,3,4] [12] [] t187577 = true := by
  decide +kernel
def t187576 : CertTree := (.advance 7 10 t209792)
theorem t187576_ok : checkTreeNode 11 72 13 [1,11,5,0,8,2,0,6,3,4] [] [] t187576 = true := by
  dsimp only [t187576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209792_ok]
  decide +kernel
def t187575 : CertTree := (.conflictDup 3 5 7 10)
theorem t187575_ok : checkTreeNode 11 72 13 [1,0,5,10,9,2,6,12,3,4] [] [] t187575 = true := by
  decide +kernel
def t187574 : CertTree := (.conflictDup 1 3 4 7)
theorem t187574_ok : checkTreeNode 11 72 13 [1,12,5,10,9,2,6,0,3,4] [] [] t187574 = true := by
  decide +kernel
def t187573 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187573_ok : checkTreeNode 11 72 13 [1,0,5,10,9,2,6,0,3,4] [12] [] t187573 = true := by
  decide +kernel
def t187572 : CertTree := (.conflictDup 1 3 7 9)
theorem t187572_ok : checkTreeNode 11 72 13 [1,10,5,9,0,2,6,12,3,4] [] [] t187572 = true := by
  decide +kernel
def t187571 : CertTree := (.conflictDup 2 4 4 6)
theorem t187571_ok : checkTreeNode 11 72 13 [1,10,5,9,12,2,6,0,3,4] [] [] t187571 = true := by
  decide +kernel
def t187570 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187570_ok : checkTreeNode 11 72 13 [1,10,5,9,0,2,6,0,3,4] [12] [] t187570 = true := by
  decide +kernel
def t187569 : CertTree := (.conflictDup 4 7 7 10)
theorem t187569_ok : checkTreeNode 11 72 13 [1,9,5,0,11,2,6,12,3,4] [] [] t187569 = true := by
  decide +kernel
def t187568 : CertTree := (.advance 4 6 t209791)
theorem t187568_ok : checkTreeNode 11 72 13 [1,9,5,12,11,2,6,0,3,4] [] [] t187568 = true := by
  dsimp only [t187568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209791_ok]
  decide +kernel
def t187567 : CertTree := (.dual 4 [(1,p 0x4c941c2108),(3,p 0x2108)] [])
theorem t187567_ok : checkTreeNode 11 72 13 [1,9,5,0,11,2,6,0,3,4] [12] [] t187567 = true := by
  decide +kernel
def t187566 : CertTree := (.conflictDup 0 3 7 9)
theorem t187566_ok : checkTreeNode 11 72 13 [1,9,5,11,0,2,6,12,3,4] [] [] t187566 = true := by
  decide +kernel
def t187565 : CertTree := (.conflictDup 1 3 4 6)
theorem t187565_ok : checkTreeNode 11 72 13 [1,9,5,11,12,2,6,0,3,4] [] [] t187565 = true := by
  decide +kernel
def t187564 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187564_ok : checkTreeNode 11 72 13 [1,9,5,11,0,2,6,0,3,4] [12] [] t187564 = true := by
  decide +kernel
def t187563 : CertTree := (.conflictDup 2 4 7 9)
theorem t187563_ok : checkTreeNode 11 72 13 [1,0,5,10,6,2,9,12,3,4] [] [] t187563 = true := by
  decide +kernel
def t187562 : CertTree := (.conflictDup 1 3 4 7)
theorem t187562_ok : checkTreeNode 11 72 13 [1,12,5,10,6,2,9,0,3,4] [] [] t187562 = true := by
  decide +kernel
def t187561 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187561_ok : checkTreeNode 11 72 13 [1,0,5,10,6,2,9,0,3,4] [12] [] t187561 = true := by
  decide +kernel
def t187560 : CertTree := (.conflictDup 4 7 7 10)
theorem t187560_ok : checkTreeNode 11 72 13 [1,9,5,0,6,2,11,12,3,4] [] [] t187560 = true := by
  decide +kernel
def t187559 : CertTree := (.advance 5 7 t209790)
theorem t187559_ok : checkTreeNode 11 72 13 [1,9,5,12,6,2,11,0,3,4] [] [] t187559 = true := by
  dsimp only [t187559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209790_ok]
  decide +kernel
def t187558 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t187558_ok : checkTreeNode 11 72 13 [1,9,5,0,6,2,11,0,3,4] [12] [] t187558 = true := by
  decide +kernel
def t187557 : CertTree := (.conflictDup 3 6 7 10)
theorem t187557_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,0,12,3,4] [] [] t187557 = true := by
  decide +kernel
def t187556 : CertTree := (.conflictDup 1 3 5 7)
theorem t187556_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,12,0,3,4] [] [] t187556 = true := by
  decide +kernel
def t187555 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t187555_ok : checkTreeNode 11 72 13 [1,9,5,11,6,2,0,0,3,4] [12] [] t187555 = true := by
  decide +kernel
def t187554 : CertTree := (.advance 1 3 t209789)
theorem t187554_ok : checkTreeNode 11 72 13 [1,8,5,6,0,2,10,0,3,4] [] [] t187554 = true := by
  dsimp only [t187554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209789_ok]
  decide +kernel
def t156685 : CertTree := (.advance 7 10 t187607)
theorem t156685_ok : checkTreeNode 11 72 12 [1,0,10,6,9,2,0,5,3,4] [] [] t156685 = true := by
  dsimp only [t156685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187607_ok]
  decide +kernel
def t156684 : CertTree := (.advance 7 10 t187606)
theorem t156684_ok : checkTreeNode 11 72 12 [1,10,9,6,0,2,0,5,3,4] [] [] t156684 = true := by
  dsimp only [t156684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187606_ok]
  decide +kernel
def t156683 : CertTree := (.dual 5 [(1,p 0x1e314824318818c2)] [])
theorem t156683_ok : checkTreeNode 11 72 12 [1,9,0,6,0,2,11,5,3,4] [] [] t156683 = true := by
  decide +kernel
def t156682 : CertTree := (.advance 7 10 t187605)
theorem t156682_ok : checkTreeNode 11 72 12 [1,9,0,6,11,2,0,5,3,4] [] [] t156682 = true := by
  dsimp only [t156682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187605_ok]
  decide +kernel
def t156681 : CertTree := (.advance 7 10 t187604)
theorem t156681_ok : checkTreeNode 11 72 12 [1,9,11,6,0,2,0,5,3,4] [] [] t156681 = true := by
  dsimp only [t156681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187604_ok]
  decide +kernel
def t156680 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t156680_ok : checkTreeNode 11 72 12 [1,9,0,6,0,2,0,5,3,4] [11] [] t156680 = true := by
  decide +kernel
def t156679 : CertTree := (.advance 7 10 t187603)
theorem t156679_ok : checkTreeNode 11 72 12 [1,0,6,10,9,2,0,5,3,4] [] [] t156679 = true := by
  dsimp only [t156679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187603_ok]
  decide +kernel
def t156678 : CertTree := (.advance 7 10 t187602)
theorem t156678_ok : checkTreeNode 11 72 12 [1,10,6,9,0,2,0,5,3,4] [] [] t156678 = true := by
  dsimp only [t156678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187602_ok]
  decide +kernel
def t156677 : CertTree := (.conflictDup 0 3 6 8)
theorem t156677_ok : checkTreeNode 11 72 12 [1,9,6,0,0,2,11,5,3,4] [] [] t156677 = true := by
  decide +kernel
def t156676 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t156676_ok : checkTreeNode 11 72 12 [1,9,6,0,11,2,0,5,3,4] [] [] t156676 = true := by
  decide +kernel
def t156675 : CertTree := (.advance 7 10 t187601)
theorem t156675_ok : checkTreeNode 11 72 12 [1,9,6,11,0,2,0,5,3,4] [] [] t156675 = true := by
  dsimp only [t156675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187601_ok]
  decide +kernel
def t156674 : CertTree := (.dual 10000 [(455,p 0x1524e61a68841842082102),(227,p 0x1320e61a68841842082102),(454,p 0x990730d34420c2104),(1591,p 0x20e71a2908),(228,p 0x1ce71a2108),(227,p 0x162108)] [])
theorem t156674_ok : checkTreeNode 11 72 12 [1,9,6,0,0,2,0,5,3,4] [11] [] t156674 = true := by
  decide +kernel
def t156673 : CertTree := (.branch false t187598 [(1,t187599),(7,t187600)])
theorem t156673_ok : checkTreeNode 11 72 12 [1,0,10,5,9,2,6,0,3,4] [] [] t156673 = true := by
  dsimp only [t156673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187598_ok,t187599_ok,t187600_ok]
  decide +kernel
def t156672 : CertTree := (.conflictDup 4 7 7 10)
theorem t156672_ok : checkTreeNode 11 72 12 [1,0,9,5,10,2,6,11,3,4] [] [] t156672 = true := by
  decide +kernel
def t156671 : CertTree := (.conflictDup 0 2 4 6)
theorem t156671_ok : checkTreeNode 11 72 12 [1,11,9,5,10,2,6,0,3,4] [] [] t156671 = true := by
  decide +kernel
def t156670 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156670_ok : checkTreeNode 11 72 12 [1,0,9,5,10,2,6,0,3,4] [11] [] t156670 = true := by
  decide +kernel
def t156669 : CertTree := (.branch false t187595 [(4,t187596),(7,t187597)])
theorem t156669_ok : checkTreeNode 11 72 12 [1,10,9,5,0,2,6,0,3,4] [] [] t156669 = true := by
  dsimp only [t156669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187595_ok,t187596_ok,t187597_ok]
  decide +kernel
def t156668 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t156668_ok : checkTreeNode 11 72 12 [1,9,0,5,0,2,6,11,3,4] [] [] t156668 = true := by
  decide +kernel
def t156667 : CertTree := (.branch false t187592 [(2,t187593),(7,t187594)])
theorem t156667_ok : checkTreeNode 11 72 12 [1,9,0,5,11,2,6,0,3,4] [] [] t156667 = true := by
  dsimp only [t156667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187592_ok,t187593_ok,t187594_ok]
  decide +kernel
def t156666 : CertTree := (.branch false t187589 [(4,t187590),(7,t187591)])
theorem t156666_ok : checkTreeNode 11 72 12 [1,9,11,5,0,2,6,0,3,4] [] [] t156666 = true := by
  dsimp only [t156666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187589_ok,t187590_ok,t187591_ok]
  decide +kernel
def t156665 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t156665_ok : checkTreeNode 11 72 12 [1,9,0,5,0,2,6,0,3,4] [11] [] t156665 = true := by
  decide +kernel
def t156664 : CertTree := (.branch false t187585 [(2,t187586),(6,t187587),(7,t187588)])
theorem t156664_ok : checkTreeNode 11 72 12 [1,9,0,5,6,2,0,0,3,4] [] [] t156664 = true := by
  dsimp only [t156664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187585_ok,t187586_ok,t187587_ok,t187588_ok]
  decide +kernel
def t156663 : CertTree := (.advance 7 9 t187584)
theorem t156663_ok : checkTreeNode 11 72 12 [1,0,6,5,8,2,0,9,3,4] [] [] t156663 = true := by
  dsimp only [t156663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187584_ok]
  decide +kernel
def t156662 : CertTree := (.branch false t187581 [(4,t187582),(6,t187583)])
theorem t156662_ok : checkTreeNode 11 72 12 [1,8,6,5,0,2,0,10,3,4] [] [] t156662 = true := by
  dsimp only [t156662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187581_ok,t187582_ok,t187583_ok]
  decide +kernel
def t156661 : CertTree := (.advance 5 7 t187580)
theorem t156661_ok : checkTreeNode 11 72 12 [1,8,6,5,0,2,10,0,3,4] [] [] t156661 = true := by
  dsimp only [t156661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187580_ok]
  decide +kernel
def t156660 : CertTree := (.conflictDup 5 7 7 10)
theorem t156660_ok : checkTreeNode 11 72 12 [1,0,5,0,8,2,11,6,3,4] [] [] t156660 = true := by
  decide +kernel
def t156659 : CertTree := (.branch false t187577 [(1,t187578),(6,t187579)])
theorem t156659_ok : checkTreeNode 11 72 12 [1,0,5,11,8,2,0,6,3,4] [] [] t156659 = true := by
  dsimp only [t156659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187577_ok,t187578_ok,t187579_ok]
  decide +kernel
def t156658 : CertTree := (.advance 0 2 t187576)
theorem t156658_ok : checkTreeNode 11 72 12 [1,11,5,0,8,2,0,6,3,4] [] [] t156658 = true := by
  dsimp only [t156658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187576_ok]
  decide +kernel
def t156657 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t156657_ok : checkTreeNode 11 72 12 [1,0,5,0,8,2,0,6,3,4] [11] [] t156657 = true := by
  decide +kernel
def t156656 : CertTree := (.branch false t187573 [(1,t187574),(7,t187575)])
theorem t156656_ok : checkTreeNode 11 72 12 [1,0,5,10,9,2,6,0,3,4] [] [] t156656 = true := by
  dsimp only [t156656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187573_ok,t187574_ok,t187575_ok]
  decide +kernel
def t156655 : CertTree := (.conflictDup 4 7 7 10)
theorem t156655_ok : checkTreeNode 11 72 12 [1,0,5,9,10,2,6,11,3,4] [] [] t156655 = true := by
  decide +kernel
def t156654 : CertTree := (.conflictDup 0 2 4 6)
theorem t156654_ok : checkTreeNode 11 72 12 [1,11,5,9,10,2,6,0,3,4] [] [] t156654 = true := by
  decide +kernel
def t156653 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156653_ok : checkTreeNode 11 72 12 [1,0,5,9,10,2,6,0,3,4] [11] [] t156653 = true := by
  decide +kernel
def t156652 : CertTree := (.branch false t187570 [(4,t187571),(7,t187572)])
theorem t156652_ok : checkTreeNode 11 72 12 [1,10,5,9,0,2,6,0,3,4] [] [] t156652 = true := by
  dsimp only [t156652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187570_ok,t187571_ok,t187572_ok]
  decide +kernel
def t156651 : CertTree := (.conflictDup 1 3 7 9)
theorem t156651_ok : checkTreeNode 11 72 12 [1,9,5,0,0,2,6,11,3,4] [] [] t156651 = true := by
  decide +kernel
def t156650 : CertTree := (.branch false t187567 [(3,t187568),(7,t187569)])
theorem t156650_ok : checkTreeNode 11 72 12 [1,9,5,0,11,2,6,0,3,4] [] [] t156650 = true := by
  dsimp only [t156650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187567_ok,t187568_ok,t187569_ok]
  decide +kernel
def t156649 : CertTree := (.branch false t187564 [(4,t187565),(7,t187566)])
theorem t156649_ok : checkTreeNode 11 72 12 [1,9,5,11,0,2,6,0,3,4] [] [] t156649 = true := by
  dsimp only [t156649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187564_ok,t187565_ok,t187566_ok]
  decide +kernel
def t156648 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t156648_ok : checkTreeNode 11 72 12 [1,9,5,0,0,2,6,0,3,4] [11] [] t156648 = true := by
  decide +kernel
def t156647 : CertTree := (.branch false t187561 [(1,t187562),(7,t187563)])
theorem t156647_ok : checkTreeNode 11 72 12 [1,0,5,10,6,2,9,0,3,4] [] [] t156647 = true := by
  dsimp only [t156647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187561_ok,t187562_ok,t187563_ok]
  decide +kernel
def t156646 : CertTree := (.conflictDup 4 7 7 10)
theorem t156646_ok : checkTreeNode 11 72 12 [1,0,5,9,6,2,10,11,3,4] [] [] t156646 = true := by
  decide +kernel
def t156645 : CertTree := (.conflictDup 0 2 5 7)
theorem t156645_ok : checkTreeNode 11 72 12 [1,11,5,9,6,2,10,0,3,4] [] [] t156645 = true := by
  decide +kernel
def t156644 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156644_ok : checkTreeNode 11 72 12 [1,0,5,9,6,2,10,0,3,4] [11] [] t156644 = true := by
  decide +kernel
def t156643 : CertTree := (.conflictDup 1 3 7 9)
theorem t156643_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,0,11,3,4] [] [] t156643 = true := by
  decide +kernel
def t156642 : CertTree := (.branch false t187558 [(3,t187559),(7,t187560)])
theorem t156642_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,11,0,3,4] [] [] t156642 = true := by
  dsimp only [t156642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187558_ok,t187559_ok,t187560_ok]
  decide +kernel
def t156641 : CertTree := (.branch false t187555 [(6,t187556),(7,t187557)])
theorem t156641_ok : checkTreeNode 11 72 12 [1,9,5,11,6,2,0,0,3,4] [] [] t156641 = true := by
  dsimp only [t156641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187555_ok,t187556_ok,t187557_ok]
  decide +kernel
def t156640 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156640_ok : checkTreeNode 11 72 12 [1,9,5,0,6,2,0,0,3,4] [11] [] t156640 = true := by
  decide +kernel
def t156639 : CertTree := (.advance 5 7 t187554)
theorem t156639_ok : checkTreeNode 11 72 12 [1,8,5,6,0,2,10,0,3,4] [] [] t156639 = true := by
  dsimp only [t156639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187554_ok]
  decide +kernel
def t119587 : CertTree := (.conflictDup 5 7 7 10)
theorem t119587_ok : checkTreeNode 11 72 11 [1,0,0,6,9,2,10,5,3,4] [] [] t119587 = true := by
  decide +kernel
def t119586 : CertTree := (.advance 4 6 t156685)
theorem t119586_ok : checkTreeNode 11 72 11 [1,0,10,6,9,2,0,5,3,4] [] [] t119586 = true := by
  dsimp only [t119586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156685_ok]
  decide +kernel
def t119585 : CertTree := (.conflictDup 0 2 4 6)
theorem t119585_ok : checkTreeNode 11 72 11 [1,10,0,6,9,2,0,5,3,4] [] [] t119585 = true := by
  decide +kernel
def t119584 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t119584_ok : checkTreeNode 11 72 11 [1,0,0,6,9,2,0,5,3,4] [10] [] t119584 = true := by
  decide +kernel
def t119583 : CertTree := (.conflictDup 5 7 7 10)
theorem t119583_ok : checkTreeNode 11 72 11 [1,0,9,6,0,2,10,5,3,4] [] [] t119583 = true := by
  decide +kernel
def t119582 : CertTree := (.conflictDup 4 6 7 10)
theorem t119582_ok : checkTreeNode 11 72 11 [1,0,9,6,10,2,0,5,3,4] [] [] t119582 = true := by
  decide +kernel
def t119581 : CertTree := (.advance 0 2 t156684)
theorem t119581_ok : checkTreeNode 11 72 11 [1,10,9,6,0,2,0,5,3,4] [] [] t119581 = true := by
  dsimp only [t119581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156684_ok]
  decide +kernel
def t119580 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119580_ok : checkTreeNode 11 72 11 [1,0,9,6,0,2,0,5,3,4] [10] [] t119580 = true := by
  decide +kernel
def t119579 : CertTree := (.branch false t156680 [(2,t156681),(4,t156682),(6,t156683)])
theorem t119579_ok : checkTreeNode 11 72 11 [1,9,0,6,0,2,0,5,3,4] [] [] t119579 = true := by
  dsimp only [t119579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156680_ok,t156681_ok,t156682_ok,t156683_ok]
  decide +kernel
def t119578 : CertTree := (.conflictDup 5 7 7 10)
theorem t119578_ok : checkTreeNode 11 72 11 [1,0,6,0,9,2,10,5,3,4] [] [] t119578 = true := by
  decide +kernel
def t119577 : CertTree := (.advance 4 6 t156679)
theorem t119577_ok : checkTreeNode 11 72 11 [1,0,6,10,9,2,0,5,3,4] [] [] t119577 = true := by
  dsimp only [t119577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156679_ok]
  decide +kernel
def t119576 : CertTree := (.conflictDup 0 2 4 6)
theorem t119576_ok : checkTreeNode 11 72 11 [1,10,6,0,9,2,0,5,3,4] [] [] t119576 = true := by
  decide +kernel
def t119575 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119575_ok : checkTreeNode 11 72 11 [1,0,6,0,9,2,0,5,3,4] [10] [] t119575 = true := by
  decide +kernel
def t119574 : CertTree := (.conflictDup 5 7 7 10)
theorem t119574_ok : checkTreeNode 11 72 11 [1,0,6,9,0,2,10,5,3,4] [] [] t119574 = true := by
  decide +kernel
def t119573 : CertTree := (.conflictDup 4 6 7 10)
theorem t119573_ok : checkTreeNode 11 72 11 [1,0,6,9,10,2,0,5,3,4] [] [] t119573 = true := by
  decide +kernel
def t119572 : CertTree := (.advance 0 2 t156678)
theorem t119572_ok : checkTreeNode 11 72 11 [1,10,6,9,0,2,0,5,3,4] [] [] t119572 = true := by
  dsimp only [t119572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156678_ok]
  decide +kernel
def t119571 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119571_ok : checkTreeNode 11 72 11 [1,0,6,9,0,2,0,5,3,4] [10] [] t119571 = true := by
  decide +kernel
def t119570 : CertTree := (.branch false t156674 [(3,t156675),(4,t156676),(6,t156677)])
theorem t119570_ok : checkTreeNode 11 72 11 [1,9,6,0,0,2,0,5,3,4] [] [] t119570 = true := by
  dsimp only [t119570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156674_ok,t156675_ok,t156676_ok,t156677_ok]
  decide +kernel
def t119569 : CertTree := (.conflictDup 4 7 7 10)
theorem t119569_ok : checkTreeNode 11 72 11 [1,0,0,5,9,2,6,10,3,4] [] [] t119569 = true := by
  decide +kernel
def t119568 : CertTree := (.advance 4 6 t156673)
theorem t119568_ok : checkTreeNode 11 72 11 [1,0,10,5,9,2,6,0,3,4] [] [] t119568 = true := by
  dsimp only [t119568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156673_ok]
  decide +kernel
def t119567 : CertTree := (.conflictDup 0 2 4 6)
theorem t119567_ok : checkTreeNode 11 72 11 [1,10,0,5,9,2,6,0,3,4] [] [] t119567 = true := by
  decide +kernel
def t119566 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t119566_ok : checkTreeNode 11 72 11 [1,0,0,5,9,2,6,0,3,4] [10] [] t119566 = true := by
  decide +kernel
def t119565 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t119565_ok : checkTreeNode 11 72 11 [1,0,9,5,0,2,6,10,3,4] [] [] t119565 = true := by
  decide +kernel
def t119564 : CertTree := (.branch false t156670 [(1,t156671),(7,t156672)])
theorem t119564_ok : checkTreeNode 11 72 11 [1,0,9,5,10,2,6,0,3,4] [] [] t119564 = true := by
  dsimp only [t119564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156670_ok,t156671_ok,t156672_ok]
  decide +kernel
def t119563 : CertTree := (.advance 0 2 t156669)
theorem t119563_ok : checkTreeNode 11 72 11 [1,10,9,5,0,2,6,0,3,4] [] [] t119563 = true := by
  dsimp only [t119563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156669_ok]
  decide +kernel
def t119562 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t119562_ok : checkTreeNode 11 72 11 [1,0,9,5,0,2,6,0,3,4] [10] [] t119562 = true := by
  decide +kernel
def t119561 : CertTree := (.branch false t156665 [(2,t156666),(4,t156667),(7,t156668)])
theorem t119561_ok : checkTreeNode 11 72 11 [1,9,0,5,0,2,6,0,3,4] [] [] t119561 = true := by
  dsimp only [t119561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156665_ok,t156666_ok,t156667_ok,t156668_ok]
  decide +kernel
def t119560 : CertTree := (.conflictDup 3 6 7 9)
theorem t119560_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,0,10,3,4] [] [] t119560 = true := by
  decide +kernel
def t119559 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t119559_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,10,0,3,4] [] [] t119559 = true := by
  decide +kernel
def t119558 : CertTree := (.conflictDup 0 2 3 5)
theorem t119558_ok : checkTreeNode 11 72 11 [1,10,9,5,6,2,0,0,3,4] [] [] t119558 = true := by
  decide +kernel
def t119557 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119557_ok : checkTreeNode 11 72 11 [1,0,9,5,6,2,0,0,3,4] [10] [] t119557 = true := by
  decide +kernel
def t119556 : CertTree := (.advance 3 5 t156664)
theorem t119556_ok : checkTreeNode 11 72 11 [1,9,0,5,6,2,0,0,3,4] [] [] t119556 = true := by
  dsimp only [t119556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156664_ok]
  decide +kernel
def t119555 : CertTree := (.advance 2 4 t156663)
theorem t119555_ok : checkTreeNode 11 72 11 [1,0,6,5,8,2,0,9,3,4] [] [] t119555 = true := by
  dsimp only [t119555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156663_ok]
  decide +kernel
def t119554 : CertTree := (.advance 2 4 t156662)
theorem t119554_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,0,10,3,4] [] [] t119554 = true := by
  dsimp only [t119554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156662_ok]
  decide +kernel
def t119553 : CertTree := (.advance 2 4 t156661)
theorem t119553_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,10,0,3,4] [] [] t119553 = true := by
  dsimp only [t119553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156661_ok]
  decide +kernel
def t119552 : CertTree := (.conflictDup 0 3 3 5)
theorem t119552_ok : checkTreeNode 11 72 11 [1,8,6,5,10,2,0,0,3,4] [] [] t119552 = true := by
  decide +kernel
def t119551 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t119551_ok : checkTreeNode 11 72 11 [1,8,6,5,0,2,0,0,3,4] [10] [] t119551 = true := by
  decide +kernel
def t119550 : CertTree := (.branch false t156657 [(1,t156658),(3,t156659),(6,t156660)])
theorem t119550_ok : checkTreeNode 11 72 11 [1,0,5,0,8,2,0,6,3,4] [] [] t119550 = true := by
  dsimp only [t119550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156657_ok,t156658_ok,t156659_ok,t156660_ok]
  decide +kernel
def t119549 : CertTree := (.conflictDup 4 7 7 10)
theorem t119549_ok : checkTreeNode 11 72 11 [1,0,5,0,9,2,6,10,3,4] [] [] t119549 = true := by
  decide +kernel
def t119548 : CertTree := (.advance 4 6 t156656)
theorem t119548_ok : checkTreeNode 11 72 11 [1,0,5,10,9,2,6,0,3,4] [] [] t119548 = true := by
  dsimp only [t119548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156656_ok]
  decide +kernel
def t119547 : CertTree := (.conflictDup 0 2 4 6)
theorem t119547_ok : checkTreeNode 11 72 11 [1,10,5,0,9,2,6,0,3,4] [] [] t119547 = true := by
  decide +kernel
def t119546 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t119546_ok : checkTreeNode 11 72 11 [1,0,5,0,9,2,6,0,3,4] [10] [] t119546 = true := by
  decide +kernel
def t119545 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t119545_ok : checkTreeNode 11 72 11 [1,0,5,9,0,2,6,10,3,4] [] [] t119545 = true := by
  decide +kernel
def t119544 : CertTree := (.branch false t156653 [(1,t156654),(7,t156655)])
theorem t119544_ok : checkTreeNode 11 72 11 [1,0,5,9,10,2,6,0,3,4] [] [] t119544 = true := by
  dsimp only [t119544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156653_ok,t156654_ok,t156655_ok]
  decide +kernel
def t119543 : CertTree := (.advance 0 2 t156652)
theorem t119543_ok : checkTreeNode 11 72 11 [1,10,5,9,0,2,6,0,3,4] [] [] t119543 = true := by
  dsimp only [t119543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156652_ok]
  decide +kernel
def t119542 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t119542_ok : checkTreeNode 11 72 11 [1,0,5,9,0,2,6,0,3,4] [10] [] t119542 = true := by
  decide +kernel
def t119541 : CertTree := (.branch false t156648 [(3,t156649),(4,t156650),(7,t156651)])
theorem t119541_ok : checkTreeNode 11 72 11 [1,9,5,0,0,2,6,0,3,4] [] [] t119541 = true := by
  dsimp only [t119541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156648_ok,t156649_ok,t156650_ok,t156651_ok]
  decide +kernel
def t119540 : CertTree := (.conflictDup 5 7 7 9)
theorem t119540_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,10,9,3,4] [] [] t119540 = true := by
  decide +kernel
def t119539 : CertTree := (.conflictDup 3 5 7 10)
theorem t119539_ok : checkTreeNode 11 72 11 [1,0,5,10,6,2,0,9,3,4] [] [] t119539 = true := by
  decide +kernel
def t119538 : CertTree := (.conflictDup 0 3 7 10)
theorem t119538_ok : checkTreeNode 11 72 11 [1,10,5,0,6,2,0,9,3,4] [] [] t119538 = true := by
  decide +kernel
def t119537 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t119537_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,0,9,3,4] [10] [] t119537 = true := by
  decide +kernel
def t119536 : CertTree := (.conflictDup 4 7 7 10)
theorem t119536_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,9,10,3,4] [] [] t119536 = true := by
  decide +kernel
def t119535 : CertTree := (.advance 5 7 t156647)
theorem t119535_ok : checkTreeNode 11 72 11 [1,0,5,10,6,2,9,0,3,4] [] [] t119535 = true := by
  dsimp only [t119535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156647_ok]
  decide +kernel
def t119534 : CertTree := (.conflictDup 0 2 5 7)
theorem t119534_ok : checkTreeNode 11 72 11 [1,10,5,0,6,2,9,0,3,4] [] [] t119534 = true := by
  decide +kernel
def t119533 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t119533_ok : checkTreeNode 11 72 11 [1,0,5,0,6,2,9,0,3,4] [10] [] t119533 = true := by
  decide +kernel
def t119532 : CertTree := (.conflictDup 3 6 7 10)
theorem t119532_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,0,10,3,4] [] [] t119532 = true := by
  decide +kernel
def t119531 : CertTree := (.branch false t156644 [(1,t156645),(7,t156646)])
theorem t119531_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,10,0,3,4] [] [] t119531 = true := by
  dsimp only [t119531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156644_ok,t156645_ok,t156646_ok]
  decide +kernel
def t119530 : CertTree := (.conflictDup 1 3 3 5)
theorem t119530_ok : checkTreeNode 11 72 11 [1,10,5,9,6,2,0,0,3,4] [] [] t119530 = true := by
  decide +kernel
def t119529 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119529_ok : checkTreeNode 11 72 11 [1,0,5,9,6,2,0,0,3,4] [10] [] t119529 = true := by
  decide +kernel
def t119528 : CertTree := (.branch false t156640 [(3,t156641),(6,t156642),(7,t156643)])
theorem t119528_ok : checkTreeNode 11 72 11 [1,9,5,0,6,2,0,0,3,4] [] [] t119528 = true := by
  dsimp only [t119528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156640_ok,t156641_ok,t156642_ok,t156643_ok]
  decide +kernel
def t119527 : CertTree := (.conflictDup 1 3 7 9)
theorem t119527_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,0,10,3,4] [] [] t119527 = true := by
  decide +kernel
def t119526 : CertTree := (.advance 2 4 t156639)
theorem t119526_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,10,0,3,4] [] [] t119526 = true := by
  dsimp only [t119526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156639_ok]
  decide +kernel
def t119525 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t119525_ok : checkTreeNode 11 72 11 [1,8,5,6,10,2,0,0,3,4] [] [] t119525 = true := by
  decide +kernel
def t119524 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t119524_ok : checkTreeNode 11 72 11 [1,8,5,6,0,2,0,0,3,4] [10] [] t119524 = true := by
  decide +kernel
def t81110 : CertTree := (.dual 8 [(1,p 0x3462904922082),(1,p 0x34629048a1082)] [])
theorem t81110_ok : checkTreeNode 11 72 10 [1,0,0,6,0,2,9,5,3,4] [] [] t81110 = true := by
  decide +kernel
def t81109 : CertTree := (.branch false t119584 [(1,t119585),(2,t119586),(6,t119587)])
theorem t81109_ok : checkTreeNode 11 72 10 [1,0,0,6,9,2,0,5,3,4] [] [] t81109 = true := by
  dsimp only [t81109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119584_ok,t119585_ok,t119586_ok,t119587_ok]
  decide +kernel
def t81108 : CertTree := (.branch false t119580 [(1,t119581),(4,t119582),(6,t119583)])
theorem t81108_ok : checkTreeNode 11 72 10 [1,0,9,6,0,2,0,5,3,4] [] [] t81108 = true := by
  dsimp only [t81108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119580_ok,t119581_ok,t119582_ok,t119583_ok]
  decide +kernel
def t81107 : CertTree := (.advance 0 2 t119579)
theorem t81107_ok : checkTreeNode 11 72 10 [1,9,0,6,0,2,0,5,3,4] [] [] t81107 = true := by
  dsimp only [t81107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119579_ok]
  decide +kernel
def t81106 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t81106_ok : checkTreeNode 11 72 10 [1,0,0,6,0,2,0,5,3,4] [9] [] t81106 = true := by
  decide +kernel
def t81105 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t81105_ok : checkTreeNode 11 72 10 [1,0,6,0,0,2,9,5,3,4] [] [] t81105 = true := by
  decide +kernel
def t81104 : CertTree := (.branch false t119575 [(1,t119576),(3,t119577),(6,t119578)])
theorem t81104_ok : checkTreeNode 11 72 10 [1,0,6,0,9,2,0,5,3,4] [] [] t81104 = true := by
  dsimp only [t81104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119575_ok,t119576_ok,t119577_ok,t119578_ok]
  decide +kernel
def t81103 : CertTree := (.branch false t119571 [(1,t119572),(4,t119573),(6,t119574)])
theorem t81103_ok : checkTreeNode 11 72 10 [1,0,6,9,0,2,0,5,3,4] [] [] t81103 = true := by
  dsimp only [t81103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119571_ok,t119572_ok,t119573_ok,t119574_ok]
  decide +kernel
def t81102 : CertTree := (.advance 0 2 t119570)
theorem t81102_ok : checkTreeNode 11 72 10 [1,9,6,0,0,2,0,5,3,4] [] [] t81102 = true := by
  dsimp only [t81102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119570_ok]
  decide +kernel
def t81101 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t81101_ok : checkTreeNode 11 72 10 [1,0,6,0,0,2,0,5,3,4] [9] [] t81101 = true := by
  decide +kernel
def t81100 : CertTree := (.dual 8 [(1,p 0x3462904922082),(1,p 0x34629048a1082)] [])
theorem t81100_ok : checkTreeNode 11 72 10 [1,0,0,5,0,2,6,9,3,4] [] [] t81100 = true := by
  decide +kernel
def t81099 : CertTree := (.branch false t119566 [(1,t119567),(2,t119568),(7,t119569)])
theorem t81099_ok : checkTreeNode 11 72 10 [1,0,0,5,9,2,6,0,3,4] [] [] t81099 = true := by
  dsimp only [t81099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119566_ok,t119567_ok,t119568_ok,t119569_ok]
  decide +kernel
def t81098 : CertTree := (.branch false t119562 [(1,t119563),(4,t119564),(7,t119565)])
theorem t81098_ok : checkTreeNode 11 72 10 [1,0,9,5,0,2,6,0,3,4] [] [] t81098 = true := by
  dsimp only [t81098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119562_ok,t119563_ok,t119564_ok,t119565_ok]
  decide +kernel
def t81097 : CertTree := (.advance 0 2 t119561)
theorem t81097_ok : checkTreeNode 11 72 10 [1,9,0,5,0,2,6,0,3,4] [] [] t81097 = true := by
  dsimp only [t81097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119561_ok]
  decide +kernel
def t81096 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t81096_ok : checkTreeNode 11 72 10 [1,0,0,5,0,2,6,0,3,4] [9] [] t81096 = true := by
  decide +kernel
def t81095 : CertTree := (.dual 2 [(1,p 0x3c739848a1082)] [])
theorem t81095_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,0,9,3,4] [] [] t81095 = true := by
  decide +kernel
def t81094 : CertTree := (.conflictDup 3 5 5 7)
theorem t81094_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,9,0,3,4] [] [] t81094 = true := by
  decide +kernel
def t81093 : CertTree := (.branch false t119557 [(1,t119558),(6,t119559),(7,t119560)])
theorem t81093_ok : checkTreeNode 11 72 10 [1,0,9,5,6,2,0,0,3,4] [] [] t81093 = true := by
  dsimp only [t81093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119557_ok,t119558_ok,t119559_ok,t119560_ok]
  decide +kernel
def t81092 : CertTree := (.advance 0 2 t119556)
theorem t81092_ok : checkTreeNode 11 72 10 [1,9,0,5,6,2,0,0,3,4] [] [] t81092 = true := by
  dsimp only [t81092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119556_ok]
  decide +kernel
def t81091 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t81091_ok : checkTreeNode 11 72 10 [1,0,0,5,6,2,0,0,3,4] [9] [] t81091 = true := by
  decide +kernel
def t81090 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81090_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,8,9,3,4] [] [] t81090 = true := by
  decide +kernel
def t81089 : CertTree := (.conflictDup 2 4 4 6)
theorem t81089_ok : checkTreeNode 11 72 10 [1,0,6,5,9,2,8,0,3,4] [] [] t81089 = true := by
  decide +kernel
def t81088 : CertTree := (.conflictDup 0 2 5 7)
theorem t81088_ok : checkTreeNode 11 72 10 [1,9,6,5,0,2,8,0,3,4] [] [] t81088 = true := by
  decide +kernel
def t81087 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81087_ok : checkTreeNode 11 72 10 [1,0,6,5,0,2,8,0,3,4] [9] [] t81087 = true := by
  decide +kernel
def t81086 : CertTree := (.advance 4 6 t119555)
theorem t81086_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,0,9,3,4] [] [] t81086 = true := by
  dsimp only [t81086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119555_ok]
  decide +kernel
def t81085 : CertTree := (.conflictDup 2 4 5 7)
theorem t81085_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,9,0,3,4] [] [] t81085 = true := by
  decide +kernel
def t81084 : CertTree := (.conflictDup 0 2 4 6)
theorem t81084_ok : checkTreeNode 11 72 10 [1,9,6,5,8,2,0,0,3,4] [] [] t81084 = true := by
  decide +kernel
def t81083 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t81083_ok : checkTreeNode 11 72 10 [1,0,6,5,8,2,0,0,3,4] [9] [] t81083 = true := by
  decide +kernel
def t81082 : CertTree := (.branch false t119551 [(4,t119552),(6,t119553),(7,t119554)])
theorem t81082_ok : checkTreeNode 11 72 10 [1,8,6,5,0,2,0,0,3,4] [] [] t81082 = true := by
  dsimp only [t81082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119551_ok,t119552_ok,t119553_ok,t119554_ok]
  decide +kernel
def t81081 : CertTree := (.advance 4 6 t119550)
theorem t81081_ok : checkTreeNode 11 72 10 [1,0,5,0,8,2,0,6,3,4] [] [] t81081 = true := by
  dsimp only [t81081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119550_ok]
  decide +kernel
def t81080 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cd10830e1882),(555,p 0xd14840e1882)] [])
theorem t81080_ok : checkTreeNode 11 72 10 [1,0,5,0,0,2,6,9,3,4] [] [] t81080 = true := by
  decide +kernel
def t81079 : CertTree := (.branch false t119546 [(1,t119547),(3,t119548),(7,t119549)])
theorem t81079_ok : checkTreeNode 11 72 10 [1,0,5,0,9,2,6,0,3,4] [] [] t81079 = true := by
  dsimp only [t81079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119546_ok,t119547_ok,t119548_ok,t119549_ok]
  decide +kernel
def t81078 : CertTree := (.branch false t119542 [(1,t119543),(4,t119544),(7,t119545)])
theorem t81078_ok : checkTreeNode 11 72 10 [1,0,5,9,0,2,6,0,3,4] [] [] t81078 = true := by
  dsimp only [t81078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119542_ok,t119543_ok,t119544_ok,t119545_ok]
  decide +kernel
def t81077 : CertTree := (.advance 0 2 t119541)
theorem t81077_ok : checkTreeNode 11 72 10 [1,9,5,0,0,2,6,0,3,4] [] [] t81077 = true := by
  dsimp only [t81077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119541_ok]
  decide +kernel
def t81076 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd1483122082),(1,p 0x10840d10840a1082)] [])
theorem t81076_ok : checkTreeNode 11 72 10 [1,0,5,0,0,2,6,0,3,4] [9] [] t81076 = true := by
  decide +kernel
def t81075 : CertTree := (.branch false t119537 [(1,t119538),(3,t119539),(6,t119540)])
theorem t81075_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,9,3,4] [] [] t81075 = true := by
  dsimp only [t81075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119537_ok,t119538_ok,t119539_ok,t119540_ok]
  decide +kernel
def t81074 : CertTree := (.branch false t119533 [(1,t119534),(3,t119535),(7,t119536)])
theorem t81074_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,9,0,3,4] [] [] t81074 = true := by
  dsimp only [t81074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119533_ok,t119534_ok,t119535_ok,t119536_ok]
  decide +kernel
def t81073 : CertTree := (.branch false t119529 [(1,t119530),(6,t119531),(7,t119532)])
theorem t81073_ok : checkTreeNode 11 72 10 [1,0,5,9,6,2,0,0,3,4] [] [] t81073 = true := by
  dsimp only [t81073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119529_ok,t119530_ok,t119531_ok,t119532_ok]
  decide +kernel
def t81072 : CertTree := (.advance 0 2 t119528)
theorem t81072_ok : checkTreeNode 11 72 10 [1,9,5,0,6,2,0,0,3,4] [] [] t81072 = true := by
  dsimp only [t81072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119528_ok]
  decide +kernel
def t81071 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t81071_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,0,3,4] [9] [] t81071 = true := by
  decide +kernel
def t81070 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81070_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,8,9,3,4] [] [] t81070 = true := by
  decide +kernel
def t81069 : CertTree := (.conflictDup 2 4 4 6)
theorem t81069_ok : checkTreeNode 11 72 10 [1,0,5,6,9,2,8,0,3,4] [] [] t81069 = true := by
  decide +kernel
def t81068 : CertTree := (.conflictDup 0 2 5 7)
theorem t81068_ok : checkTreeNode 11 72 10 [1,9,5,6,0,2,8,0,3,4] [] [] t81068 = true := by
  decide +kernel
def t81067 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81067_ok : checkTreeNode 11 72 10 [1,0,5,6,0,2,8,0,3,4] [9] [] t81067 = true := by
  decide +kernel
def t81066 : CertTree := (.conflictDup 3 6 7 10)
theorem t81066_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,0,9,3,4] [] [] t81066 = true := by
  decide +kernel
def t81065 : CertTree := (.conflictDup 2 4 5 7)
theorem t81065_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,9,0,3,4] [] [] t81065 = true := by
  decide +kernel
def t81064 : CertTree := (.conflictDup 0 2 4 6)
theorem t81064_ok : checkTreeNode 11 72 10 [1,9,5,6,8,2,0,0,3,4] [] [] t81064 = true := by
  decide +kernel
def t81063 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t81063_ok : checkTreeNode 11 72 10 [1,0,5,6,8,2,0,0,3,4] [9] [] t81063 = true := by
  decide +kernel
def t81062 : CertTree := (.branch false t119524 [(4,t119525),(6,t119526),(7,t119527)])
theorem t81062_ok : checkTreeNode 11 72 10 [1,8,5,6,0,2,0,0,3,4] [] [] t81062 = true := by
  dsimp only [t81062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119524_ok,t119525_ok,t119526_ok,t119527_ok]
  decide +kernel
def t47361 : CertTree := (.branch false t81106 [(1,t81107),(2,t81108),(4,t81109),(6,t81110)])
theorem t47361_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,0,5,3,4] [] [] t47361 = true := by
  dsimp only [t47361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81106_ok,t81107_ok,t81108_ok,t81109_ok,t81110_ok]
  decide +kernel
def t47360 : CertTree := (.branch false t81101 [(1,t81102),(3,t81103),(4,t81104),(6,t81105)])
theorem t47360_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,0,5,3,4] [] [] t47360 = true := by
  dsimp only [t47360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81101_ok,t81102_ok,t81103_ok,t81104_ok,t81105_ok]
  decide +kernel
def t47359 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t47359_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,8,6,3,4] [] [] t47359 = true := by
  decide +kernel
def t47358 : CertTree := (.conflictDup 3 5 7 10)
theorem t47358_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,0,6,3,4] [] [] t47358 = true := by
  decide +kernel
def t47357 : CertTree := (.conflictDup 2 4 7 10)
theorem t47357_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,0,6,3,4] [] [] t47357 = true := by
  decide +kernel
def t47356 : CertTree := (.conflictDup 0 2 7 9)
theorem t47356_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,0,6,3,4] [] [] t47356 = true := by
  decide +kernel
def t47355 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t47355_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,0,6,3,4] [8] [] t47355 = true := by
  decide +kernel
def t47354 : CertTree := (.branch false t81096 [(1,t81097),(2,t81098),(4,t81099),(7,t81100)])
theorem t47354_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,6,0,3,4] [] [] t47354 = true := by
  dsimp only [t47354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81096_ok,t81097_ok,t81098_ok,t81099_ok,t81100_ok]
  decide +kernel
def t47353 : CertTree := (.branch false t81091 [(1,t81092),(2,t81093),(6,t81094),(7,t81095)])
theorem t47353_ok : checkTreeNode 11 72 9 [1,0,0,5,6,2,0,0,3,4] [] [] t47353 = true := by
  dsimp only [t47353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81091_ok,t81092_ok,t81093_ok,t81094_ok,t81095_ok]
  decide +kernel
def t47352 : CertTree := (.conflictDup 2 4 7 9)
theorem t47352_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,0,8,3,4] [] [] t47352 = true := by
  decide +kernel
def t47351 : CertTree := (.branch false t81087 [(1,t81088),(4,t81089),(7,t81090)])
theorem t47351_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,8,0,3,4] [] [] t47351 = true := by
  dsimp only [t47351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81087_ok,t81088_ok,t81089_ok,t81090_ok]
  decide +kernel
def t47350 : CertTree := (.branch false t81083 [(1,t81084),(6,t81085),(7,t81086)])
theorem t47350_ok : checkTreeNode 11 72 9 [1,0,6,5,8,2,0,0,3,4] [] [] t47350 = true := by
  dsimp only [t47350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81083_ok,t81084_ok,t81085_ok,t81086_ok]
  decide +kernel
def t47349 : CertTree := (.advance 0 2 t81082)
theorem t47349_ok : checkTreeNode 11 72 9 [1,8,6,5,0,2,0,0,3,4] [] [] t47349 = true := by
  dsimp only [t47349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81082_ok]
  decide +kernel
def t47348 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47348_ok : checkTreeNode 11 72 9 [1,0,6,5,0,2,0,0,3,4] [8] [] t47348 = true := by
  decide +kernel
def t47347 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t47347_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,8,6,3,4] [] [] t47347 = true := by
  decide +kernel
def t47346 : CertTree := (.advance 7 9 t81081)
theorem t47346_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,0,6,3,4] [] [] t47346 = true := by
  dsimp only [t47346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81081_ok]
  decide +kernel
def t47345 : CertTree := (.conflictDup 2 4 7 10)
theorem t47345_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,0,6,3,4] [] [] t47345 = true := by
  decide +kernel
def t47344 : CertTree := (.conflictDup 1 3 7 10)
theorem t47344_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,0,6,3,4] [] [] t47344 = true := by
  decide +kernel
def t47343 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t47343_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,0,6,3,4] [8] [] t47343 = true := by
  decide +kernel
def t47342 : CertTree := (.branch false t81076 [(1,t81077),(3,t81078),(4,t81079),(7,t81080)])
theorem t47342_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,6,0,3,4] [] [] t47342 = true := by
  dsimp only [t47342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81076_ok,t81077_ok,t81078_ok,t81079_ok,t81080_ok]
  decide +kernel
def t47341 : CertTree := (.branch false t81071 [(1,t81072),(3,t81073),(6,t81074),(7,t81075)])
theorem t47341_ok : checkTreeNode 11 72 9 [1,0,5,0,6,2,0,0,3,4] [] [] t47341 = true := by
  dsimp only [t47341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81071_ok,t81072_ok,t81073_ok,t81074_ok,t81075_ok]
  decide +kernel
def t47340 : CertTree := (.conflictDup 2 4 7 9)
theorem t47340_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,0,8,3,4] [] [] t47340 = true := by
  decide +kernel
def t47339 : CertTree := (.branch false t81067 [(1,t81068),(4,t81069),(7,t81070)])
theorem t47339_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,8,0,3,4] [] [] t47339 = true := by
  dsimp only [t47339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81067_ok,t81068_ok,t81069_ok,t81070_ok]
  decide +kernel
def t47338 : CertTree := (.branch false t81063 [(1,t81064),(6,t81065),(7,t81066)])
theorem t47338_ok : checkTreeNode 11 72 9 [1,0,5,6,8,2,0,0,3,4] [] [] t47338 = true := by
  dsimp only [t47338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81063_ok,t81064_ok,t81065_ok,t81066_ok]
  decide +kernel
def t47337 : CertTree := (.advance 0 2 t81062)
theorem t47337_ok : checkTreeNode 11 72 9 [1,8,5,6,0,2,0,0,3,4] [] [] t47337 = true := by
  dsimp only [t47337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81062_ok]
  decide +kernel
def t47336 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47336_ok : checkTreeNode 11 72 9 [1,0,5,6,0,2,0,0,3,4] [8] [] t47336 = true := by
  decide +kernel
def t23762 : CertTree := (.advance 7 9 t47361)
theorem t23762_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,5,3,4] [] [] t23762 = true := by
  dsimp only [t23762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47361_ok]
  decide +kernel
def t23761 : CertTree := (.advance 7 9 t47360)
theorem t23761_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,5,3,4] [] [] t23761 = true := by
  dsimp only [t23761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47360_ok]
  decide +kernel
def t23760 : CertTree := (.branch false t47355 [(1,t47356),(2,t47357),(4,t47358),(6,t47359)])
theorem t23760_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,6,3,4] [] [] t23760 = true := by
  dsimp only [t23760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47355_ok,t47356_ok,t47357_ok,t47358_ok,t47359_ok]
  decide +kernel
def t23759 : CertTree := (.advance 5 7 t47354)
theorem t23759_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,6,0,3,4] [] [] t23759 = true := by
  dsimp only [t23759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47354_ok]
  decide +kernel
def t23758 : CertTree := (.advance 4 6 t47353)
theorem t23758_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,0,3,4] [] [] t23758 = true := by
  dsimp only [t23758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47353_ok]
  decide +kernel
def t23757 : CertTree := (.branch false t47348 [(1,t47349),(4,t47350),(6,t47351),(7,t47352)])
theorem t23757_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,0,3,4] [] [] t23757 = true := by
  dsimp only [t23757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47348_ok,t47349_ok,t47350_ok,t47351_ok,t47352_ok]
  decide +kernel
def t23756 : CertTree := (.branch false t47343 [(1,t47344),(3,t47345),(4,t47346),(6,t47347)])
theorem t23756_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,6,3,4] [] [] t23756 = true := by
  dsimp only [t23756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47343_ok,t47344_ok,t47345_ok,t47346_ok,t47347_ok]
  decide +kernel
def t23755 : CertTree := (.advance 5 7 t47342)
theorem t23755_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,6,0,3,4] [] [] t23755 = true := by
  dsimp only [t23755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47342_ok]
  decide +kernel
def t23754 : CertTree := (.advance 4 6 t47341)
theorem t23754_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,0,3,4] [] [] t23754 = true := by
  dsimp only [t23754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47341_ok]
  decide +kernel
def t23753 : CertTree := (.branch false t47336 [(1,t47337),(4,t47338),(6,t47339),(7,t47340)])
theorem t23753_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,0,3,4] [] [] t23753 = true := by
  dsimp only [t23753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47336_ok,t47337_ok,t47338_ok,t47339_ok,t47340_ok]
  decide +kernel
def t9348 : CertTree := (.conflictDup 5 7 7 9)
theorem t9348_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,5,3,4] [] [] t9348 = true := by
  decide +kernel
def t9347 : CertTree := (.conflictDup 4 6 7 9)
theorem t9347_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,5,3,4] [] [] t9347 = true := by
  decide +kernel
def t9346 : CertTree := (.advance 8 10 t23762)
theorem t9346_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,5,3,4] [] [] t9346 = true := by
  dsimp only [t9346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23762_ok]
  decide +kernel
def t9345 : CertTree := (.advance 8 10 t23761)
theorem t9345_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,5,3,4] [] [] t9345 = true := by
  dsimp only [t9345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23761_ok]
  decide +kernel
def t9344 : CertTree := (.conflictDup 0 2 8 10)
theorem t9344_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,5,3,4] [] [] t9344 = true := by
  decide +kernel
def t9343 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9343_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,5,3,4] [6] [] t9343 = true := by
  decide +kernel
def t9342 : CertTree := (.advance 8 10 t23760)
theorem t9342_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,6,3,4] [] [] t9342 = true := by
  dsimp only [t9342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23760_ok]
  decide +kernel
def t9341 : CertTree := (.advance 8 10 t23759)
theorem t9341_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,0,3,4] [] [] t9341 = true := by
  dsimp only [t9341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23759_ok]
  decide +kernel
def t9340 : CertTree := (.advance 8 10 t23758)
theorem t9340_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,0,3,4] [] [] t9340 = true := by
  dsimp only [t9340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23758_ok]
  decide +kernel
def t9339 : CertTree := (.advance 8 10 t23757)
theorem t9339_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,0,3,4] [] [] t9339 = true := by
  dsimp only [t9339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23757_ok]
  decide +kernel
def t9338 : CertTree := (.conflictDup 0 2 8 10)
theorem t9338_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,0,3,4] [] [] t9338 = true := by
  decide +kernel
def t9337 : CertTree := (.dual 20 [(2,p 0xaaa49cc3c72906922082),(1,p 0xa9e39cc34629048e1882),(2,p 0xa1082)] [])
theorem t9337_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,0,3,4] [6] [] t9337 = true := by
  decide +kernel
def t9336 : CertTree := (.advance 8 10 t23756)
theorem t9336_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,6,3,4] [] [] t9336 = true := by
  dsimp only [t9336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23756_ok]
  decide +kernel
def t9335 : CertTree := (.advance 8 10 t23755)
theorem t9335_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,0,3,4] [] [] t9335 = true := by
  dsimp only [t9335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23755_ok]
  decide +kernel
def t9334 : CertTree := (.advance 8 10 t23754)
theorem t9334_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,0,3,4] [] [] t9334 = true := by
  dsimp only [t9334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23754_ok]
  decide +kernel
def t9333 : CertTree := (.advance 8 10 t23753)
theorem t9333_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,0,3,4] [] [] t9333 = true := by
  dsimp only [t9333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23753_ok]
  decide +kernel
def t9332 : CertTree := (.conflictDup 0 2 8 10)
theorem t9332_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,0,3,4] [] [] t9332 = true := by
  decide +kernel
def t9331 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t9331_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,0,3,4] [6] [] t9331 = true := by
  decide +kernel
def t2864 : CertTree := (.dual 10001 [(893,p 0x2aaaa41cc3c62905922082),(357,p 0x2aaa241cc3c629048e1882),(357,p 0x2aa9e39cc34629048e1882),(179,p 0x2aa9e39cc34529038e1882),(357,p 0xaa278e730629438a1082),(178,p 0xa4a439ce14a50a1082)] [])
theorem t2864_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,0,0,3] [5] [] t2864 = true := by
  decide +kernel
def t2855 : CertTree := (.branch false t9343 [(1,t9344),(2,t9345),(3,t9346),(4,t9347),(6,t9348)])
theorem t2855_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,5,3,4] [] [] t2855 = true := by
  dsimp only [t2855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9343_ok,t9344_ok,t9345_ok,t9346_ok,t9347_ok,t9348_ok]
  decide +kernel
def t2854 : CertTree := (.conflictDup 5 7 8 10)
theorem t2854_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,0,3,4] [] [] t2854 = true := by
  decide +kernel
def t2853 : CertTree := (.conflictDup 4 6 8 10)
theorem t2853_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,0,3,4] [] [] t2853 = true := by
  decide +kernel
def t2852 : CertTree := (.branch false t9337 [(1,t9338),(2,t9339),(4,t9340),(6,t9341),(7,t9342)])
theorem t2852_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,0,3,4] [] [] t2852 = true := by
  dsimp only [t2852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9337_ok,t9338_ok,t9339_ok,t9340_ok,t9341_ok,t9342_ok]
  decide +kernel
def t2851 : CertTree := (.branch false t9331 [(1,t9332),(3,t9333),(4,t9334),(6,t9335),(7,t9336)])
theorem t2851_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,0,3,4] [] [] t2851 = true := by
  dsimp only [t2851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9331_ok,t9332_ok,t9333_ok,t9334_ok,t9335_ok,t9336_ok]
  decide +kernel
end Pure11L72
