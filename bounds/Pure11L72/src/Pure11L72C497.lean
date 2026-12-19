import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230076 : CertTree := (.conflictDup 2 5 6 8)
theorem t230076_ok : checkTreeNode 11 72 18 [1,14,10,9,3,4,17,5,6,2] [] [] t230076 = true := by
  decide +kernel
def t230075 : CertTree := (.dual 1 [] [])
theorem t230075_ok : checkTreeNode 11 72 18 [1,14,10,9,3,4,0,5,6,2] [17] [] t230075 = true := by
  decide +kernel
def t229171 : CertTree := (.branch false t230075 [(6,t230076)])
theorem t229171_ok : checkTreeNode 11 72 17 [1,14,10,9,3,4,0,5,6,2] [] [] t229171 = true := by
  dsimp only [t229171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230075_ok,t230076_ok]
  decide +kernel
def t227062 : CertTree := (.advance 3 6 t229171)
theorem t227062_ok : checkTreeNode 11 72 16 [1,14,10,9,3,4,0,5,6,2] [] [] t227062 = true := by
  dsimp only [t227062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229171_ok]
  decide +kernel
def t227061 : CertTree := (.conflictDup 0 5 6 10)
theorem t227061_ok : checkTreeNode 11 72 16 [1,9,15,5,3,4,14,6,11,2] [] [] t227061 = true := by
  decide +kernel
def t227060 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227060_ok : checkTreeNode 11 72 16 [1,9,0,5,3,4,14,6,11,2] [15] [] t227060 = true := by
  decide +kernel
def t223063 : CertTree := (.conflictDup 2 4 6 8)
theorem t223063_ok : checkTreeNode 11 72 15 [1,0,10,9,3,4,14,5,6,2] [] [] t223063 = true := by
  decide +kernel
def t223062 : CertTree := (.advance 0 2 t227062)
theorem t223062_ok : checkTreeNode 11 72 15 [1,14,10,9,3,4,0,5,6,2] [] [] t223062 = true := by
  dsimp only [t223062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227062_ok]
  decide +kernel
def t223061 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t223061_ok : checkTreeNode 11 72 15 [1,0,10,9,3,4,0,5,6,2] [14] [] t223061 = true := by
  decide +kernel
def t223060 : CertTree := (.conflictDup 3 5 6 8)
theorem t223060_ok : checkTreeNode 11 72 15 [1,9,0,14,3,4,12,5,6,2] [] [] t223060 = true := by
  decide +kernel
def t223059 : CertTree := (.conflictDup 1 3 6 9)
theorem t223059_ok : checkTreeNode 11 72 15 [1,9,14,0,3,4,12,5,6,2] [] [] t223059 = true := by
  decide +kernel
def t223058 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t223058_ok : checkTreeNode 11 72 15 [1,9,0,0,3,4,12,5,6,2] [14] [] t223058 = true := by
  decide +kernel
def t223057 : CertTree := (.conflictDup 1 3 4 7)
theorem t223057_ok : checkTreeNode 11 72 15 [1,9,12,0,3,4,14,5,6,2] [] [] t223057 = true := by
  decide +kernel
def t223056 : CertTree := (.conflictDup 1 3 3 6)
theorem t223056_ok : checkTreeNode 11 72 15 [1,9,12,14,3,4,0,5,6,2] [] [] t223056 = true := by
  decide +kernel
def t223055 : CertTree := (.dual 1 [] [])
theorem t223055_ok : checkTreeNode 11 72 15 [1,9,12,0,3,4,0,5,6,2] [14] [] t223055 = true := by
  decide +kernel
def t223054 : CertTree := (.branch false t227060 [(2,t227061)])
theorem t223054_ok : checkTreeNode 11 72 15 [1,9,0,5,3,4,14,6,11,2] [] [] t223054 = true := by
  dsimp only [t223054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227060_ok,t227061_ok]
  decide +kernel
def t223053 : CertTree := (.conflictDup 2 4 7 10)
theorem t223053_ok : checkTreeNode 11 72 15 [1,9,14,5,3,4,0,6,11,2] [] [] t223053 = true := by
  decide +kernel
def t223052 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t223052_ok : checkTreeNode 11 72 15 [1,9,0,5,3,4,0,6,11,2] [14] [] t223052 = true := by
  decide +kernel
def t213649 : CertTree := (.branch false t223061 [(1,t223062),(6,t223063)])
theorem t213649_ok : checkTreeNode 11 72 14 [1,0,10,9,3,4,0,5,6,2] [] [] t213649 = true := by
  dsimp only [t213649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223061_ok,t223062_ok,t223063_ok]
  decide +kernel
def t213648 : CertTree := (.branch false t223058 [(2,t223059),(3,t223060)])
theorem t213648_ok : checkTreeNode 11 72 14 [1,9,0,0,3,4,12,5,6,2] [] [] t213648 = true := by
  dsimp only [t213648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223058_ok,t223059_ok,t223060_ok]
  decide +kernel
def t213647 : CertTree := (.branch false t223055 [(3,t223056),(6,t223057)])
theorem t213647_ok : checkTreeNode 11 72 14 [1,9,12,0,3,4,0,5,6,2] [] [] t213647 = true := by
  dsimp only [t213647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223055_ok,t223056_ok,t223057_ok]
  decide +kernel
def t213646 : CertTree := (.branch false t223052 [(2,t223053),(6,t223054)])
theorem t213646_ok : checkTreeNode 11 72 14 [1,9,0,5,3,4,0,6,11,2] [] [] t213646 = true := by
  dsimp only [t213646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223052_ok,t223053_ok,t223054_ok]
  decide +kernel
def t194875 : CertTree := (.advance 7 10 t213649)
theorem t194875_ok : checkTreeNode 11 72 13 [1,0,10,9,3,4,0,5,6,2] [] [] t194875 = true := by
  dsimp only [t194875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213649_ok]
  decide +kernel
def t194874 : CertTree := (.advance 7 10 t213648)
theorem t194874_ok : checkTreeNode 11 72 13 [1,9,0,0,3,4,12,5,6,2] [] [] t194874 = true := by
  dsimp only [t194874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213648_ok]
  decide +kernel
def t194873 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194873_ok : checkTreeNode 11 72 13 [1,9,0,12,3,4,0,5,6,2] [] [] t194873 = true := by
  decide +kernel
def t194872 : CertTree := (.advance 7 10 t213647)
theorem t194872_ok : checkTreeNode 11 72 13 [1,9,12,0,3,4,0,5,6,2] [] [] t194872 = true := by
  dsimp only [t194872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213647_ok]
  decide +kernel
def t194871 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t194871_ok : checkTreeNode 11 72 13 [1,9,0,0,3,4,0,5,6,2] [12] [] t194871 = true := by
  decide +kernel
def t194870 : CertTree := (.advance 8 10 t213646)
theorem t194870_ok : checkTreeNode 11 72 13 [1,9,0,5,3,4,0,6,11,2] [] [] t194870 = true := by
  dsimp only [t194870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213646_ok]
  decide +kernel
def t166068 : CertTree := (.advance 3 5 t194875)
theorem t166068_ok : checkTreeNode 11 72 12 [1,0,10,9,3,4,0,5,6,2] [] [] t166068 = true := by
  dsimp only [t166068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194875_ok]
  decide +kernel
def t166067 : CertTree := (.branch false t194871 [(2,t194872),(3,t194873),(6,t194874)])
theorem t166067_ok : checkTreeNode 11 72 12 [1,9,0,0,3,4,0,5,6,2] [] [] t166067 = true := by
  dsimp only [t166067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194871_ok,t194872_ok,t194873_ok,t194874_ok]
  decide +kernel
def t166066 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(1666,p 0x10840a1082)] [])
theorem t166066_ok : checkTreeNode 11 72 12 [1,0,10,0,3,4,5,11,6,2] [] [] t166066 = true := by
  decide +kernel
def t166065 : CertTree := (.dual 10005 [(556,p 0xa94838a418520a2104162882),(2777,p 0x21080a1082)] [])
theorem t166065_ok : checkTreeNode 11 72 12 [1,0,10,11,3,4,5,0,6,2] [] [] t166065 = true := by
  decide +kernel
def t166064 : CertTree := (.conflictDup 0 2 4 7)
theorem t166064_ok : checkTreeNode 11 72 12 [1,11,10,0,3,4,5,0,6,2] [] [] t166064 = true := by
  decide +kernel
def t166063 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t166063_ok : checkTreeNode 11 72 12 [1,0,10,0,3,4,5,0,6,2] [11] [] t166063 = true := by
  decide +kernel
def t166062 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t166062_ok : checkTreeNode 11 72 12 [1,0,6,0,3,4,5,11,8,2] [] [] t166062 = true := by
  decide +kernel
def t166061 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041e3882),(385,p 0xa1082)] [])
theorem t166061_ok : checkTreeNode 11 72 12 [1,0,6,11,3,4,5,0,8,2] [] [] t166061 = true := by
  decide +kernel
def t166060 : CertTree := (.conflictDup 0 2 4 7)
theorem t166060_ok : checkTreeNode 11 72 12 [1,11,6,0,3,4,5,0,8,2] [] [] t166060 = true := by
  decide +kernel
def t166059 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t166059_ok : checkTreeNode 11 72 12 [1,0,6,0,3,4,5,0,8,2] [11] [] t166059 = true := by
  decide +kernel
def t166058 : CertTree := (.advance 3 6 t194870)
theorem t166058_ok : checkTreeNode 11 72 12 [1,9,0,5,3,4,0,6,11,2] [] [] t166058 = true := by
  dsimp only [t166058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194870_ok]
  decide +kernel
def t166057 : CertTree := (.dual 13 [(1,p 0x2a5250292714930a49452483c618830c2),(1,p 0x4a52)] [])
theorem t166057_ok : checkTreeNode 11 72 12 [1,9,0,5,3,4,11,6,0,2] [] [] t166057 = true := by
  decide +kernel
def t166056 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c8)] [])
theorem t166056_ok : checkTreeNode 11 72 12 [1,9,11,5,3,4,0,6,0,2] [] [] t166056 = true := by
  decide +kernel
def t166055 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t166055_ok : checkTreeNode 11 72 12 [1,9,0,5,3,4,0,6,0,2] [11] [] t166055 = true := by
  decide +kernel
def t129490 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t129490_ok : checkTreeNode 11 72 11 [1,0,0,9,3,4,10,5,6,2] [] [] t129490 = true := by
  decide +kernel
def t129489 : CertTree := (.advance 7 9 t166068)
theorem t129489_ok : checkTreeNode 11 72 11 [1,0,10,9,3,4,0,5,6,2] [] [] t129489 = true := by
  dsimp only [t129489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166068_ok]
  decide +kernel
def t129488 : CertTree := (.conflictDup 0 2 7 9)
theorem t129488_ok : checkTreeNode 11 72 11 [1,10,0,9,3,4,0,5,6,2] [] [] t129488 = true := by
  decide +kernel
def t129487 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129487_ok : checkTreeNode 11 72 11 [1,0,0,9,3,4,0,5,6,2] [10] [] t129487 = true := by
  decide +kernel
def t129486 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t129486_ok : checkTreeNode 11 72 11 [1,0,9,0,3,4,10,5,6,2] [] [] t129486 = true := by
  decide +kernel
def t129485 : CertTree := (.conflictDup 3 5 7 10)
theorem t129485_ok : checkTreeNode 11 72 11 [1,0,9,10,3,4,0,5,6,2] [] [] t129485 = true := by
  decide +kernel
def t129484 : CertTree := (.conflictDup 0 2 7 9)
theorem t129484_ok : checkTreeNode 11 72 11 [1,10,9,0,3,4,0,5,6,2] [] [] t129484 = true := by
  decide +kernel
def t129483 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129483_ok : checkTreeNode 11 72 11 [1,0,9,0,3,4,0,5,6,2] [10] [] t129483 = true := by
  decide +kernel
def t129482 : CertTree := (.advance 7 9 t166067)
theorem t129482_ok : checkTreeNode 11 72 11 [1,9,0,0,3,4,0,5,6,2] [] [] t129482 = true := by
  dsimp only [t129482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166067_ok]
  decide +kernel
def t129481 : CertTree := (.conflictDup 2 5 7 10)
theorem t129481_ok : checkTreeNode 11 72 11 [1,0,8,6,3,4,0,5,10,2] [] [] t129481 = true := by
  decide +kernel
def t129480 : CertTree := (.conflictDup 2 4 5 7)
theorem t129480_ok : checkTreeNode 11 72 11 [1,0,8,6,3,4,10,5,0,2] [] [] t129480 = true := by
  decide +kernel
def t129479 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t129479_ok : checkTreeNode 11 72 11 [1,10,8,6,3,4,0,5,0,2] [] [] t129479 = true := by
  decide +kernel
def t129478 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t129478_ok : checkTreeNode 11 72 11 [1,0,8,6,3,4,0,5,0,2] [10] [] t129478 = true := by
  decide +kernel
def t129477 : CertTree := (.conflictDup 0 3 7 9)
theorem t129477_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,0,5,10,2] [] [] t129477 = true := by
  decide +kernel
def t129476 : CertTree := (.conflictDup 0 3 6 8)
theorem t129476_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,10,5,0,2] [] [] t129476 = true := by
  decide +kernel
def t129475 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t129475_ok : checkTreeNode 11 72 11 [1,8,6,10,3,4,0,5,0,2] [] [] t129475 = true := by
  decide +kernel
def t129474 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t129474_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,0,5,0,2] [10] [] t129474 = true := by
  decide +kernel
def t129473 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t129473_ok : checkTreeNode 11 72 11 [1,0,0,0,3,4,5,10,6,2] [] [] t129473 = true := by
  decide +kernel
def t129472 : CertTree := (.dual 16 [(1,p 0x2a520e290614828841079a3082),(3,p 0x842038a1082)] [])
theorem t129472_ok : checkTreeNode 11 72 11 [1,0,0,10,3,4,5,0,6,2] [] [] t129472 = true := by
  decide +kernel
def t129471 : CertTree := (.branch false t166063 [(1,t166064),(3,t166065),(7,t166066)])
theorem t129471_ok : checkTreeNode 11 72 11 [1,0,10,0,3,4,5,0,6,2] [] [] t129471 = true := by
  dsimp only [t129471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166063_ok,t166064_ok,t166065_ok,t166066_ok]
  decide +kernel
def t129470 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t129470_ok : checkTreeNode 11 72 11 [1,10,0,0,3,4,5,0,6,2] [] [] t129470 = true := by
  decide +kernel
def t129469 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t129469_ok : checkTreeNode 11 72 11 [1,0,0,0,3,4,5,0,6,2] [10] [] t129469 = true := by
  decide +kernel
def t129468 : CertTree := (.branch false t166059 [(1,t166060),(3,t166061),(7,t166062)])
theorem t129468_ok : checkTreeNode 11 72 11 [1,0,6,0,3,4,5,0,8,2] [] [] t129468 = true := by
  dsimp only [t129468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166059_ok,t166060_ok,t166061_ok,t166062_ok]
  decide +kernel
def t129467 : CertTree := (.conflictDup 4 7 7 10)
theorem t129467_ok : checkTreeNode 11 72 11 [1,0,0,5,3,4,10,6,9,2] [] [] t129467 = true := by
  decide +kernel
def t129466 : CertTree := (.conflictDup 2 4 7 9)
theorem t129466_ok : checkTreeNode 11 72 11 [1,0,10,5,3,4,0,6,9,2] [] [] t129466 = true := by
  decide +kernel
def t129465 : CertTree := (.conflictDup 0 2 8 10)
theorem t129465_ok : checkTreeNode 11 72 11 [1,10,0,5,3,4,0,6,9,2] [] [] t129465 = true := by
  decide +kernel
def t129464 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129464_ok : checkTreeNode 11 72 11 [1,0,0,5,3,4,0,6,9,2] [10] [] t129464 = true := by
  decide +kernel
def t129463 : CertTree := (.conflictDup 3 6 8 10)
theorem t129463_ok : checkTreeNode 11 72 11 [1,0,9,5,3,4,0,6,10,2] [] [] t129463 = true := by
  decide +kernel
def t129462 : CertTree := (.conflictDup 2 4 5 7)
theorem t129462_ok : checkTreeNode 11 72 11 [1,0,9,5,3,4,10,6,0,2] [] [] t129462 = true := by
  decide +kernel
def t129461 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t129461_ok : checkTreeNode 11 72 11 [1,10,9,5,3,4,0,6,0,2] [] [] t129461 = true := by
  decide +kernel
def t129460 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t129460_ok : checkTreeNode 11 72 11 [1,0,9,5,3,4,0,6,0,2] [10] [] t129460 = true := by
  decide +kernel
def t129459 : CertTree := (.branch false t166055 [(2,t166056),(6,t166057),(8,t166058)])
theorem t129459_ok : checkTreeNode 11 72 11 [1,9,0,5,3,4,0,6,0,2] [] [] t129459 = true := by
  dsimp only [t129459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166055_ok,t166056_ok,t166057_ok,t166058_ok]
  decide +kernel
def t89908 : CertTree := (.conflictDup 5 7 7 10)
theorem t89908_ok : checkTreeNode 11 72 10 [1,0,0,0,3,4,9,5,6,2] [] [] t89908 = true := by
  decide +kernel
def t89907 : CertTree := (.branch false t129487 [(1,t129488),(2,t129489),(6,t129490)])
theorem t89907_ok : checkTreeNode 11 72 10 [1,0,0,9,3,4,0,5,6,2] [] [] t89907 = true := by
  dsimp only [t89907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129487_ok,t129488_ok,t129489_ok,t129490_ok]
  decide +kernel
def t89906 : CertTree := (.branch false t129483 [(1,t129484),(3,t129485),(6,t129486)])
theorem t89906_ok : checkTreeNode 11 72 10 [1,0,9,0,3,4,0,5,6,2] [] [] t89906 = true := by
  dsimp only [t89906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129483_ok,t129484_ok,t129485_ok,t129486_ok]
  decide +kernel
def t89905 : CertTree := (.advance 0 2 t129482)
theorem t89905_ok : checkTreeNode 11 72 10 [1,9,0,0,3,4,0,5,6,2] [] [] t89905 = true := by
  dsimp only [t89905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129482_ok]
  decide +kernel
def t89904 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t89904_ok : checkTreeNode 11 72 10 [1,0,0,0,3,4,0,5,6,2] [9] [] t89904 = true := by
  decide +kernel
def t89903 : CertTree := (.branch false t129478 [(1,t129479),(6,t129480),(8,t129481)])
theorem t89903_ok : checkTreeNode 11 72 10 [1,0,8,6,3,4,0,5,0,2] [] [] t89903 = true := by
  dsimp only [t89903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129478_ok,t129479_ok,t129480_ok,t129481_ok]
  decide +kernel
def t89902 : CertTree := (.conflictDup 5 7 7 9)
theorem t89902_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,9,5,8,2] [] [] t89902 = true := by
  decide +kernel
def t89901 : CertTree := (.conflictDup 2 4 7 10)
theorem t89901_ok : checkTreeNode 11 72 10 [1,0,6,9,3,4,0,5,8,2] [] [] t89901 = true := by
  decide +kernel
def t89900 : CertTree := (.conflictDup 0 2 8 10)
theorem t89900_ok : checkTreeNode 11 72 10 [1,9,6,0,3,4,0,5,8,2] [] [] t89900 = true := by
  decide +kernel
def t89899 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t89899_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,0,5,8,2] [9] [] t89899 = true := by
  decide +kernel
def t89898 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t89898_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,8,5,9,2] [] [] t89898 = true := by
  decide +kernel
def t89897 : CertTree := (.conflictDup 3 5 5 7)
theorem t89897_ok : checkTreeNode 11 72 10 [1,0,6,9,3,4,8,5,0,2] [] [] t89897 = true := by
  decide +kernel
def t89896 : CertTree := (.conflictDup 1 3 4 7)
theorem t89896_ok : checkTreeNode 11 72 10 [1,9,6,0,3,4,8,5,0,2] [] [] t89896 = true := by
  decide +kernel
def t89895 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t89895_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,8,5,0,2] [9] [] t89895 = true := by
  decide +kernel
def t89894 : CertTree := (.conflictDup 3 5 8 10)
theorem t89894_ok : checkTreeNode 11 72 10 [1,0,6,8,3,4,0,5,9,2] [] [] t89894 = true := by
  decide +kernel
def t89893 : CertTree := (.conflictDup 2 4 6 8)
theorem t89893_ok : checkTreeNode 11 72 10 [1,0,6,8,3,4,9,5,0,2] [] [] t89893 = true := by
  decide +kernel
def t89892 : CertTree := (.conflictDup 1 3 3 6)
theorem t89892_ok : checkTreeNode 11 72 10 [1,9,6,8,3,4,0,5,0,2] [] [] t89892 = true := by
  decide +kernel
def t89891 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t89891_ok : checkTreeNode 11 72 10 [1,0,6,8,3,4,0,5,0,2] [9] [] t89891 = true := by
  decide +kernel
def t89890 : CertTree := (.branch false t129474 [(3,t129475),(6,t129476),(8,t129477)])
theorem t89890_ok : checkTreeNode 11 72 10 [1,8,6,0,3,4,0,5,0,2] [] [] t89890 = true := by
  dsimp only [t89890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129474_ok,t129475_ok,t129476_ok,t129477_ok]
  decide +kernel
def t89889 : CertTree := (.branch false t129469 [(1,t129470),(2,t129471),(3,t129472),(7,t129473)])
theorem t89889_ok : checkTreeNode 11 72 10 [1,0,0,0,3,4,5,0,6,2] [] [] t89889 = true := by
  dsimp only [t89889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129469_ok,t129470_ok,t129471_ok,t129472_ok,t129473_ok]
  decide +kernel
def t89888 : CertTree := (.advance 8 10 t129468)
theorem t89888_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,5,0,8,2] [] [] t89888 = true := by
  dsimp only [t89888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129468_ok]
  decide +kernel
def t89887 : CertTree := (.branch false t129464 [(1,t129465),(2,t129466),(6,t129467)])
theorem t89887_ok : checkTreeNode 11 72 10 [1,0,0,5,3,4,0,6,9,2] [] [] t89887 = true := by
  dsimp only [t89887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129464_ok,t129465_ok,t129466_ok,t129467_ok]
  decide +kernel
def t89886 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t89886_ok : checkTreeNode 11 72 10 [1,0,0,5,3,4,9,6,0,2] [] [] t89886 = true := by
  decide +kernel
def t89885 : CertTree := (.branch false t129460 [(1,t129461),(6,t129462),(8,t129463)])
theorem t89885_ok : checkTreeNode 11 72 10 [1,0,9,5,3,4,0,6,0,2] [] [] t89885 = true := by
  dsimp only [t89885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129460_ok,t129461_ok,t129462_ok,t129463_ok]
  decide +kernel
def t89884 : CertTree := (.advance 0 2 t129459)
theorem t89884_ok : checkTreeNode 11 72 10 [1,9,0,5,3,4,0,6,0,2] [] [] t89884 = true := by
  dsimp only [t89884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129459_ok]
  decide +kernel
def t89883 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t89883_ok : checkTreeNode 11 72 10 [1,0,0,5,3,4,0,6,0,2] [9] [] t89883 = true := by
  decide +kernel
def t54120 : CertTree := (.branch false t89904 [(1,t89905),(2,t89906),(3,t89907),(6,t89908)])
theorem t54120_ok : checkTreeNode 11 72 9 [1,0,0,0,3,4,0,5,6,2] [] [] t54120 = true := by
  dsimp only [t54120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89904_ok,t89905_ok,t89906_ok,t89907_ok,t89908_ok]
  decide +kernel
def t54119 : CertTree := (.conflictDup 3 6 7 9)
theorem t54119_ok : checkTreeNode 11 72 9 [1,0,0,6,3,4,0,5,8,2] [] [] t54119 = true := by
  decide +kernel
def t54118 : CertTree := (.conflictDup 3 6 6 8)
theorem t54118_ok : checkTreeNode 11 72 9 [1,0,0,6,3,4,8,5,0,2] [] [] t54118 = true := by
  decide +kernel
def t54117 : CertTree := (.advance 3 5 t89903)
theorem t54117_ok : checkTreeNode 11 72 9 [1,0,8,6,3,4,0,5,0,2] [] [] t54117 = true := by
  dsimp only [t54117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89903_ok]
  decide +kernel
def t54116 : CertTree := (.conflictDup 0 2 3 5)
theorem t54116_ok : checkTreeNode 11 72 9 [1,8,0,6,3,4,0,5,0,2] [] [] t54116 = true := by
  decide +kernel
def t54115 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t54115_ok : checkTreeNode 11 72 9 [1,0,0,6,3,4,0,5,0,2] [8] [] t54115 = true := by
  decide +kernel
def t54114 : CertTree := (.branch false t89899 [(1,t89900),(3,t89901),(6,t89902)])
theorem t54114_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,0,5,8,2] [] [] t54114 = true := by
  dsimp only [t54114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89899_ok,t89900_ok,t89901_ok,t89902_ok]
  decide +kernel
def t54113 : CertTree := (.branch false t89895 [(1,t89896),(3,t89897),(8,t89898)])
theorem t54113_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,8,5,0,2] [] [] t54113 = true := by
  dsimp only [t54113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89895_ok,t89896_ok,t89897_ok,t89898_ok]
  decide +kernel
def t54112 : CertTree := (.branch false t89891 [(1,t89892),(6,t89893),(8,t89894)])
theorem t54112_ok : checkTreeNode 11 72 9 [1,0,6,8,3,4,0,5,0,2] [] [] t54112 = true := by
  dsimp only [t54112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89891_ok,t89892_ok,t89893_ok,t89894_ok]
  decide +kernel
def t54111 : CertTree := (.advance 0 2 t89890)
theorem t54111_ok : checkTreeNode 11 72 9 [1,8,6,0,3,4,0,5,0,2] [] [] t54111 = true := by
  dsimp only [t54111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89890_ok]
  decide +kernel
def t54110 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f18831a3082),(555,p 0x2a52503c739839ca18840e1882),(556,p 0x1529281e39cc14840e1882)] [])
theorem t54110_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,0,5,0,2] [8] [] t54110 = true := by
  decide +kernel
def t54109 : CertTree := (.advance 5 7 t89889)
theorem t54109_ok : checkTreeNode 11 72 9 [1,0,0,0,3,4,5,0,6,2] [] [] t54109 = true := by
  dsimp only [t54109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89889_ok]
  decide +kernel
def t54108 : CertTree := (.advance 5 7 t89888)
theorem t54108_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,5,0,8,2] [] [] t54108 = true := by
  dsimp only [t54108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89888_ok]
  decide +kernel
def t54107 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e29261492911c83162882),(277,p 0x2a525014840e1882),(1111,p 0x2a4a5014840e1882)] [])
theorem t54107_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,5,8,0,2] [] [] t54107 = true := by
  decide +kernel
def t54106 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t54106_ok : checkTreeNode 11 72 9 [1,0,6,8,3,4,5,0,0,2] [] [] t54106 = true := by
  decide +kernel
def t54105 : CertTree := (.conflictDup 0 2 5 7)
theorem t54105_ok : checkTreeNode 11 72 9 [1,8,6,0,3,4,5,0,0,2] [] [] t54105 = true := by
  decide +kernel
def t54104 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t54104_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,5,0,0,2] [8] [] t54104 = true := by
  decide +kernel
def t54103 : CertTree := (.branch false t89883 [(1,t89884),(2,t89885),(6,t89886),(8,t89887)])
theorem t54103_ok : checkTreeNode 11 72 9 [1,0,0,5,3,4,0,6,0,2] [] [] t54103 = true := by
  dsimp only [t54103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89883_ok,t89884_ok,t89885_ok,t89886_ok,t89887_ok]
  decide +kernel
def t27786 : CertTree := (.advance 8 10 t54120)
theorem t27786_ok : checkTreeNode 11 72 8 [1,0,0,0,3,4,0,5,6,2] [] [] t27786 = true := by
  dsimp only [t27786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54120_ok]
  decide +kernel
def t27785 : CertTree := (.branch false t54115 [(1,t54116),(2,t54117),(6,t54118),(8,t54119)])
theorem t27785_ok : checkTreeNode 11 72 8 [1,0,0,6,3,4,0,5,0,2] [] [] t27785 = true := by
  dsimp only [t27785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54115_ok,t54116_ok,t54117_ok,t54118_ok,t54119_ok]
  decide +kernel
def t27784 : CertTree := (.branch false t54110 [(1,t54111),(3,t54112),(6,t54113),(8,t54114)])
theorem t27784_ok : checkTreeNode 11 72 8 [1,0,6,0,3,4,0,5,0,2] [] [] t27784 = true := by
  dsimp only [t27784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54110_ok,t54111_ok,t54112_ok,t54113_ok,t54114_ok]
  decide +kernel
def t27783 : CertTree := (.advance 8 10 t54109)
theorem t27783_ok : checkTreeNode 11 72 8 [1,0,0,0,3,4,5,0,6,2] [] [] t27783 = true := by
  dsimp only [t27783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54109_ok]
  decide +kernel
def t27782 : CertTree := (.branch false t54104 [(1,t54105),(3,t54106),(7,t54107),(8,t54108)])
theorem t27782_ok : checkTreeNode 11 72 8 [1,0,6,0,3,4,5,0,0,2] [] [] t27782 = true := by
  dsimp only [t27782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54104_ok,t54105_ok,t54106_ok,t54107_ok,t54108_ok]
  decide +kernel
def t27781 : CertTree := (.advance 3 5 t54103)
theorem t27781_ok : checkTreeNode 11 72 8 [1,0,0,5,3,4,0,6,0,2] [] [] t27781 = true := by
  dsimp only [t27781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54103_ok]
  decide +kernel
def t11509 : CertTree := (.advance 4 6 t27786)
theorem t11509_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,0,5,6,2] [] [] t11509 = true := by
  dsimp only [t11509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27786_ok]
  decide +kernel
def t11508 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11508_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,6,5,0,2] [] [] t11508 = true := by
  decide +kernel
def t11507 : CertTree := (.advance 4 6 t27785)
theorem t11507_ok : checkTreeNode 11 72 7 [1,0,0,6,3,4,0,5,0,2] [] [] t11507 = true := by
  dsimp only [t11507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27785_ok]
  decide +kernel
def t11506 : CertTree := (.advance 4 6 t27784)
theorem t11506_ok : checkTreeNode 11 72 7 [1,0,6,0,3,4,0,5,0,2] [] [] t11506 = true := by
  dsimp only [t11506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27784_ok]
  decide +kernel
def t11505 : CertTree := (.conflictDup 0 2 4 6)
theorem t11505_ok : checkTreeNode 11 72 7 [1,6,0,0,3,4,0,5,0,2] [] [] t11505 = true := by
  decide +kernel
def t11504 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11504_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,0,5,0,2] [6] [] t11504 = true := by
  decide +kernel
def t11503 : CertTree := (.advance 4 6 t27783)
theorem t11503_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,5,0,6,2] [] [] t11503 = true := by
  dsimp only [t11503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27783_ok]
  decide +kernel
def t11502 : CertTree := (.dual 9998 [(294,p 0xa94940a49c524c29252279e3882),(294,p 0xa94940a49c524c2925227962882),(1177,p 0x29291238a1082),(882,p 0xa4a438a1082)] [])
theorem t11502_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,5,6,0,2] [] [] t11502 = true := by
  decide +kernel
def t11501 : CertTree := (.conflictDup 3 5 5 7)
theorem t11501_ok : checkTreeNode 11 72 7 [1,0,0,6,3,4,5,0,0,2] [] [] t11501 = true := by
  decide +kernel
def t11500 : CertTree := (.advance 4 6 t27782)
theorem t11500_ok : checkTreeNode 11 72 7 [1,0,6,0,3,4,5,0,0,2] [] [] t11500 = true := by
  dsimp only [t11500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27782_ok]
  decide +kernel
def t11499 : CertTree := (.conflictDup 0 2 4 6)
theorem t11499_ok : checkTreeNode 11 72 7 [1,6,0,0,3,4,5,0,0,2] [] [] t11499 = true := by
  decide +kernel
def t11498 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11498_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,5,0,0,2] [6] [] t11498 = true := by
  decide +kernel
def t11497 : CertTree := (.conflictDup 3 5 8 10)
theorem t11497_ok : checkTreeNode 11 72 7 [1,0,0,5,3,4,0,0,6,2] [] [] t11497 = true := by
  decide +kernel
def t11496 : CertTree := (.advance 4 6 t27781)
theorem t11496_ok : checkTreeNode 11 72 7 [1,0,0,5,3,4,0,6,0,2] [] [] t11496 = true := by
  dsimp only [t11496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27781_ok]
  decide +kernel
def t11495 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11495_ok : checkTreeNode 11 72 7 [1,0,0,5,3,4,6,0,0,2] [] [] t11495 = true := by
  decide +kernel
def t11494 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11494_ok : checkTreeNode 11 72 7 [1,0,6,5,3,4,0,0,0,2] [] [] t11494 = true := by
  decide +kernel
def t11493 : CertTree := (.conflictDup 0 2 4 6)
theorem t11493_ok : checkTreeNode 11 72 7 [1,6,0,5,3,4,0,0,0,2] [] [] t11493 = true := by
  decide +kernel
def t11492 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11492_ok : checkTreeNode 11 72 7 [1,0,0,5,3,4,0,0,0,2] [6] [] t11492 = true := by
  decide +kernel
def t3646 : CertTree := (.dual 10004 [(313,p 0x2aa94839320c51e6962882),(312,p 0x2aa94839120c51e5962882),(313,p 0x2aa9483911cc51a5922082),(625,p 0x2aa90838f1cc51638e1882),(312,p 0x29290a1082)] [])
theorem t3646_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,0,0,2] [5] [] t3646 = true := by
  decide +kernel
def t3645 : CertTree := (.conflictDup 4 6 8 10)
theorem t3645_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,0,5,2] [] [] t3645 = true := by
  decide +kernel
def t3644 : CertTree := (.branch false t11504 [(1,t11505),(2,t11506),(3,t11507),(6,t11508),(8,t11509)])
theorem t3644_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,5,0,2] [] [] t3644 = true := by
  dsimp only [t3644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11504_ok,t11505_ok,t11506_ok,t11507_ok,t11508_ok,t11509_ok]
  decide +kernel
def t3643 : CertTree := (.branch false t11498 [(1,t11499),(2,t11500),(3,t11501),(7,t11502),(8,t11503)])
theorem t3643_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,5,0,0,2] [] [] t3643 = true := by
  dsimp only [t3643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11498_ok,t11499_ok,t11500_ok,t11501_ok,t11502_ok,t11503_ok]
  decide +kernel
def t3642 : CertTree := (.branch false t11492 [(1,t11493),(2,t11494),(6,t11495),(7,t11496),(8,t11497)])
theorem t3642_ok : checkTreeNode 11 72 6 [1,0,0,5,3,4,0,0,0,2] [] [] t3642 = true := by
  dsimp only [t3642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11492_ok,t11493_ok,t11494_ok,t11495_ok,t11496_ok,t11497_ok]
  decide +kernel
end Pure11L72
