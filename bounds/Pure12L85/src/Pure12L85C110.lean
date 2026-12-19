import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210869 : CertTree := (.conflictDup 3 5 8 11)
theorem t210869_ok : checkTreeNode 12 85 17 [3,8,1,16,6,13,4,10,15,5,2] [] [] t210869 = true := by
  decide +kernel
def t210868 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210868_ok : checkTreeNode 12 85 17 [3,8,1,0,6,13,4,10,15,5,2] [16] [] t210868 = true := by
  decide +kernel
def t210132 : CertTree := (.branch false t210868 [(3,t210869)])
theorem t210132_ok : checkTreeNode 12 85 16 [3,8,1,0,6,13,4,10,15,5,2] [] [] t210132 = true := by
  dsimp only [t210132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210868_ok,t210869_ok]
  decide +kernel
def t210131 : CertTree := (.conflictDup 0 4 5 8)
theorem t210131_ok : checkTreeNode 12 85 16 [3,8,1,15,6,13,4,10,0,5,2] [] [] t210131 = true := by
  decide +kernel
def t210130 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210130_ok : checkTreeNode 12 85 16 [3,8,1,0,6,13,4,10,0,5,2] [15] [] t210130 = true := by
  decide +kernel
def t207697 : CertTree := (.branch false t210130 [(3,t210131),(8,t210132)])
theorem t207697_ok : checkTreeNode 12 85 15 [3,8,1,0,6,13,4,10,0,5,2] [] [] t207697 = true := by
  dsimp only [t207697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210130_ok,t210131_ok,t210132_ok]
  decide +kernel
def t200892 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t200892_ok : checkTreeNode 12 85 14 [3,8,1,0,6,0,4,10,13,5,2] [] [] t200892 = true := by
  decide +kernel
def t200891 : CertTree := (.advance 6 8 t207697)
theorem t200891_ok : checkTreeNode 12 85 14 [3,8,1,0,6,13,4,10,0,5,2] [] [] t200891 = true := by
  dsimp only [t200891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207697_ok]
  decide +kernel
def t200890 : CertTree := (.conflictDup 2 4 6 8)
theorem t200890_ok : checkTreeNode 12 85 14 [3,8,1,13,6,0,4,10,0,5,2] [] [] t200890 = true := by
  decide +kernel
def t200889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200889_ok : checkTreeNode 12 85 14 [3,8,1,0,6,0,4,10,0,5,2] [13] [] t200889 = true := by
  decide +kernel
def t184976 : CertTree := (.branch false t200889 [(3,t200890),(5,t200891),(8,t200892)])
theorem t184976_ok : checkTreeNode 12 85 13 [3,8,1,0,6,0,4,10,0,5,2] [] [] t184976 = true := by
  dsimp only [t184976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200889_ok,t200890_ok,t200891_ok,t200892_ok]
  decide +kernel
def t155812 : CertTree := (.advance 0 3 t184976)
theorem t155812_ok : checkTreeNode 12 85 12 [3,8,1,0,6,0,4,10,0,5,2] [] [] t155812 = true := by
  dsimp only [t155812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184976_ok]
  decide +kernel
def t115777 : CertTree := (.dual 9999 [(714,p 0x2e520e44731458a41852082902),(2143,p 0x890838f18c5122106)] [])
theorem t115777_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,4,0,10,5,2] [] [] t115777 = true := by
  decide +kernel
def t115776 : CertTree := (.advance 0 2 t155812)
theorem t115776_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,4,10,0,5,2] [] [] t115776 = true := by
  dsimp only [t115776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155812_ok]
  decide +kernel
def t115775 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t115775_ok : checkTreeNode 12 85 11 [3,8,1,0,6,10,4,0,0,5,2] [] [] t115775 = true := by
  decide +kernel
def t115774 : CertTree := (.conflictDup 0 2 2 4)
theorem t115774_ok : checkTreeNode 12 85 11 [3,8,1,10,6,0,4,0,0,5,2] [] [] t115774 = true := by
  decide +kernel
def t115773 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115773_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,4,0,0,5,2] [10] [] t115773 = true := by
  decide +kernel
def t76604 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76604_ok : checkTreeNode 12 85 10 [3,0,1,0,6,0,4,8,9,5,2] [] [] t76604 = true := by
  decide +kernel
def t76603 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x16948910830e1882)] [])
theorem t76603_ok : checkTreeNode 12 85 10 [3,0,1,0,6,9,4,8,0,5,2] [] [] t76603 = true := by
  decide +kernel
def t76602 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76602_ok : checkTreeNode 12 85 10 [3,0,1,9,6,0,4,8,0,5,2] [] [] t76602 = true := by
  decide +kernel
def t76601 : CertTree := (.conflictDup 0 2 6 8)
theorem t76601_ok : checkTreeNode 12 85 10 [3,9,1,0,6,0,4,8,0,5,2] [] [] t76601 = true := by
  decide +kernel
def t76600 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76600_ok : checkTreeNode 12 85 10 [3,0,1,0,6,0,4,8,0,5,2] [9] [] t76600 = true := by
  decide +kernel
def t76599 : CertTree := (.branch false t115773 [(3,t115774),(5,t115775),(7,t115776),(8,t115777)])
theorem t76599_ok : checkTreeNode 12 85 10 [3,8,1,0,6,0,4,0,0,5,2] [] [] t76599 = true := by
  dsimp only [t76599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115773_ok,t115774_ok,t115775_ok,t115776_ok,t115777_ok]
  decide +kernel
def t41412 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41412_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,4,8,6,5,2] [] [] t41412 = true := by
  decide +kernel
def t41411 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83162082),(1333,p 0x421034910830e1882)] [])
theorem t41411_ok : checkTreeNode 12 85 9 [3,0,1,0,0,8,4,0,6,5,2] [] [] t41411 = true := by
  decide +kernel
def t41410 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41410_ok : checkTreeNode 12 85 9 [3,0,1,0,8,0,4,0,6,5,2] [] [] t41410 = true := by
  decide +kernel
def t41409 : CertTree := (.dual 10002 [(147,p 0x5cb41c99e39481ca3162882),(1029,p 0x5c941c89e314814a3122082),(442,p 0x4c841c79e294814a3122082)] [])
theorem t41409_ok : checkTreeNode 12 85 9 [3,0,1,8,0,0,4,0,6,5,2] [] [] t41409 = true := by
  decide +kernel
def t41408 : CertTree := (.conflictDup 0 2 8 10)
theorem t41408_ok : checkTreeNode 12 85 9 [3,8,1,0,0,0,4,0,6,5,2] [] [] t41408 = true := by
  decide +kernel
def t41407 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t41407_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,4,0,6,5,2] [8] [] t41407 = true := by
  decide +kernel
def t41406 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83162082),(1333,p 0x421034910830e1882)] [])
theorem t41406_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,4,0,8,5,2] [] [] t41406 = true := by
  decide +kernel
def t41405 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41405_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,4,8,0,5,2] [] [] t41405 = true := by
  decide +kernel
def t41404 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41404_ok : checkTreeNode 12 85 9 [3,0,1,0,8,6,4,0,0,5,2] [] [] t41404 = true := by
  decide +kernel
def t41403 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41403_ok : checkTreeNode 12 85 9 [3,0,1,8,0,6,4,0,0,5,2] [] [] t41403 = true := by
  decide +kernel
def t41402 : CertTree := (.dual 4 [(1,p 0x1721081a2108),(1,p 0x132108162108),(1,p 0x2108162108),(1,p 0x84202108)] [])
theorem t41402_ok : checkTreeNode 12 85 9 [3,8,1,0,0,6,4,0,0,5,2] [] [] t41402 = true := by
  decide +kernel
def t41401 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41401_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,4,0,0,5,2] [8] [] t41401 = true := by
  decide +kernel
def t41400 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41400_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,4,0,8,5,2] [] [] t41400 = true := by
  decide +kernel
def t41399 : CertTree := (.branch false t76600 [(1,t76601),(3,t76602),(5,t76603),(8,t76604)])
theorem t41399_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,4,8,0,5,2] [] [] t41399 = true := by
  dsimp only [t41399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76600_ok,t76601_ok,t76602_ok,t76603_ok,t76604_ok]
  decide +kernel
def t41398 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41398_ok : checkTreeNode 12 85 9 [3,0,1,0,6,8,4,0,0,5,2] [] [] t41398 = true := by
  decide +kernel
def t41397 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41397_ok : checkTreeNode 12 85 9 [3,0,1,8,6,0,4,0,0,5,2] [] [] t41397 = true := by
  decide +kernel
def t41396 : CertTree := (.advance 1 3 t76599)
theorem t41396_ok : checkTreeNode 12 85 9 [3,8,1,0,6,0,4,0,0,5,2] [] [] t41396 = true := by
  dsimp only [t41396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76599_ok]
  decide +kernel
def t41395 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41395_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,4,0,0,5,2] [8] [] t41395 = true := by
  decide +kernel
def t20463 : CertTree := (.branch false t41407 [(1,t41408),(3,t41409),(4,t41410),(5,t41411),(7,t41412)])
theorem t20463_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,4,0,6,5,2] [] [] t20463 = true := by
  dsimp only [t20463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41407_ok,t41408_ok,t41409_ok,t41410_ok,t41411_ok,t41412_ok]
  decide +kernel
def t20462 : CertTree := (.branch false t41401 [(1,t41402),(3,t41403),(4,t41404),(7,t41405),(8,t41406)])
theorem t20462_ok : checkTreeNode 12 85 8 [3,0,1,0,0,6,4,0,0,5,2] [] [] t20462 = true := by
  dsimp only [t20462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41401_ok,t41402_ok,t41403_ok,t41404_ok,t41405_ok,t41406_ok]
  decide +kernel
def t20461 : CertTree := (.branch false t41395 [(1,t41396),(3,t41397),(5,t41398),(7,t41399),(8,t41400)])
theorem t20461_ok : checkTreeNode 12 85 8 [3,0,1,0,6,0,4,0,0,5,2] [] [] t20461 = true := by
  dsimp only [t20461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41395_ok,t41396_ok,t41397_ok,t41398_ok,t41399_ok,t41400_ok]
  decide +kernel
def t20460 : CertTree := (.conflictDup 6 8 8 10)
theorem t20460_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,4,7,5,6,2] [] [] t20460 = true := by
  decide +kernel
def t20459 : CertTree := (.conflictDup 5 7 8 10)
theorem t20459_ok : checkTreeNode 12 85 8 [3,0,1,0,0,7,4,0,5,6,2] [] [] t20459 = true := by
  decide +kernel
def t20458 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20458_ok : checkTreeNode 12 85 8 [3,0,1,0,7,0,4,0,5,6,2] [] [] t20458 = true := by
  decide +kernel
def t20457 : CertTree := (.conflictDup 2 4 9 11)
theorem t20457_ok : checkTreeNode 12 85 8 [3,0,1,7,0,0,4,0,5,6,2] [] [] t20457 = true := by
  decide +kernel
def t20456 : CertTree := (.conflictDup 1 3 9 11)
theorem t20456_ok : checkTreeNode 12 85 8 [3,7,1,0,0,0,4,0,5,6,2] [] [] t20456 = true := by
  decide +kernel
def t20455 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20455_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,4,0,5,6,2] [7] [] t20455 = true := by
  decide +kernel
def t20454 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20454_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,4,0,7,6,2] [] [] t20454 = true := by
  decide +kernel
def t20453 : CertTree := (.dual 10000 [(217,p 0xb96940b49c990628f1883162882),(761,p 0xb96940b49c990628d1883162882),(218,p 0x12948f18c50e1882),(326,p 0x18c60e1882)] [])
theorem t20453_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,4,7,0,6,2] [] [] t20453 = true := by
  decide +kernel
def t20452 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20452_ok : checkTreeNode 12 85 8 [3,0,1,0,5,7,4,0,0,6,2] [] [] t20452 = true := by
  decide +kernel
def t20451 : CertTree := (.conflictDup 2 4 9 11)
theorem t20451_ok : checkTreeNode 12 85 8 [3,0,1,7,5,0,4,0,0,6,2] [] [] t20451 = true := by
  decide +kernel
def t20450 : CertTree := (.conflictDup 1 3 9 11)
theorem t20450_ok : checkTreeNode 12 85 8 [3,7,1,0,5,0,4,0,0,6,2] [] [] t20450 = true := by
  decide +kernel
def t20449 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20449_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,4,0,0,6,2] [7] [] t20449 = true := by
  decide +kernel
def t9465 : CertTree := (.advance 9 11 t20463)
theorem t9465_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,0,6,5,2] [] [] t9465 = true := by
  dsimp only [t9465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20463_ok]
  decide +kernel
def t9464 : CertTree := (.dual 10003 [(606,p 0x172d2816939344f1883162882),(455,p 0x172d2814939144b1483122082),(303,p 0x12948f2c910830e1882),(303,p 0xf14a50e1882)] [])
theorem t9464_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,6,0,5,2] [] [] t9464 = true := by
  decide +kernel
def t9463 : CertTree := (.advance 9 11 t20462)
theorem t9463_ok : checkTreeNode 12 85 7 [3,0,1,0,0,6,4,0,0,5,2] [] [] t9463 = true := by
  dsimp only [t9463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20462_ok]
  decide +kernel
def t9462 : CertTree := (.advance 9 11 t20461)
theorem t9462_ok : checkTreeNode 12 85 7 [3,0,1,0,6,0,4,0,0,5,2] [] [] t9462 = true := by
  dsimp only [t9462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20461_ok]
  decide +kernel
def t9461 : CertTree := (.conflictDup 2 4 9 11)
theorem t9461_ok : checkTreeNode 12 85 7 [3,0,1,6,0,0,4,0,0,5,2] [] [] t9461 = true := by
  decide +kernel
def t9460 : CertTree := (.conflictDup 1 3 9 11)
theorem t9460_ok : checkTreeNode 12 85 7 [3,6,1,0,0,0,4,0,0,5,2] [] [] t9460 = true := by
  decide +kernel
def t9459 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9459_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,0,0,5,2] [6] [] t9459 = true := by
  decide +kernel
def t9458 : CertTree := (.branch false t20455 [(1,t20456),(3,t20457),(4,t20458),(5,t20459),(7,t20460)])
theorem t9458_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,0,5,6,2] [] [] t9458 = true := by
  dsimp only [t9458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20455_ok,t20456_ok,t20457_ok,t20458_ok,t20459_ok,t20460_ok]
  decide +kernel
def t9457 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t9457_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,6,5,0,2] [] [] t9457 = true := by
  decide +kernel
def t9456 : CertTree := (.dual 10004 [(313,p 0x2e5a925cb41c520c44f1c83162882),(312,p 0x2e5a925ca41c4a0c3cd1883122082),(313,p 0x2e5a924c941c420c3cb1483122082),(625,p 0x172d4926420e3c910830e1882),(312,p 0x2e5a9234910830e1882)] [])
theorem t9456_ok : checkTreeNode 12 85 7 [3,0,1,0,0,6,4,0,5,0,2] [] [] t9456 = true := by
  decide +kernel
def t9455 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9455_ok : checkTreeNode 12 85 7 [3,0,1,0,6,0,4,0,5,0,2] [] [] t9455 = true := by
  decide +kernel
def t9454 : CertTree := (.dual 10002 [(690,p 0x2e5a925cb41c99e39481ca3162882),(172,p 0x2e5a925cb41c99e394818a3122082),(345,p 0x172d4926420e3cb14a4122082),(345,p 0x172d4910840f14a50e1882),(172,p 0xb528318c)] [])
theorem t9454_ok : checkTreeNode 12 85 7 [3,0,1,6,0,0,4,0,5,0,2] [] [] t9454 = true := by
  decide +kernel
def t9453 : CertTree := (.dual 10001 [(833,p 0x2e5a924c941c89e58a41852082102),(834,p 0x2e5a924c941c89e58841842082102),(1666,p 0x5a9421081a294a)] [])
theorem t9453_ok : checkTreeNode 12 85 7 [3,6,1,0,0,0,4,0,5,0,2] [] [] t9453 = true := by
  decide +kernel
def t9452 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t9452_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,4,0,5,0,2] [6] [] t9452 = true := by
  decide +kernel
def t9451 : CertTree := (.branch false t20449 [(1,t20450),(3,t20451),(5,t20452),(7,t20453),(8,t20454)])
theorem t9451_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,4,0,0,6,2] [] [] t9451 = true := by
  dsimp only [t9451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20449_ok,t20450_ok,t20451_ok,t20452_ok,t20453_ok,t20454_ok]
  decide +kernel
def t9450 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9450_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,4,0,6,0,2] [] [] t9450 = true := by
  decide +kernel
def t9449 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9449_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,4,6,0,0,2] [] [] t9449 = true := by
  decide +kernel
def t9448 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9448_ok : checkTreeNode 12 85 7 [3,0,1,0,5,6,4,0,0,0,2] [] [] t9448 = true := by
  decide +kernel
def t9447 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9447_ok : checkTreeNode 12 85 7 [3,0,1,6,5,0,4,0,0,0,2] [] [] t9447 = true := by
  decide +kernel
def t9446 : CertTree := (.dual 9999 [(185,p 0x2ebae5a0e4c831478c41852082902),(926,p 0x2eba64a0e44731458a41852082102),(370,p 0xbae992838f1cc5162906),(186,p 0x174d121071e318a),(1481,p 0x174c8420318c)] [])
theorem t9446_ok : checkTreeNode 12 85 7 [3,6,1,0,5,0,4,0,0,0,2] [] [] t9446 = true := by
  decide +kernel
def t9445 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9445_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,4,0,0,0,2] [6] [] t9445 = true := by
  decide +kernel
def t3734 : CertTree := (.branch false t9459 [(1,t9460),(3,t9461),(4,t9462),(5,t9463),(7,t9464),(8,t9465)])
theorem t3734_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,4,0,0,5,2] [] [] t3734 = true := by
  dsimp only [t3734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9459_ok,t9460_ok,t9461_ok,t9462_ok,t9463_ok,t9464_ok,t9465_ok]
  decide +kernel
def t3733 : CertTree := (.branch false t9452 [(1,t9453),(3,t9454),(4,t9455),(5,t9456),(7,t9457),(9,t9458)])
theorem t3733_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,4,0,5,0,2] [] [] t3733 = true := by
  dsimp only [t3733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9452_ok,t9453_ok,t9454_ok,t9455_ok,t9456_ok,t9457_ok,t9458_ok]
  decide +kernel
def t3732 : CertTree := (.dual 10000 [(638,p 0x5d72d2816939344f1883162882),(107,p 0x5d72d2816939344b1483162882),(106,p 0x5d72d2816939144b1483162882),(106,p 0x5d72d2816939144b1483122082),(320,p 0xb9294912c910830e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t3732_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,4,5,0,0,2] [] [] t3732 = true := by
  decide +kernel
def t3731 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3731_ok : checkTreeNode 12 85 6 [3,0,1,0,0,5,4,0,0,0,2] [] [] t3731 = true := by
  decide +kernel
def t3730 : CertTree := (.branch false t9445 [(1,t9446),(3,t9447),(5,t9448),(7,t9449),(8,t9450),(9,t9451)])
theorem t3730_ok : checkTreeNode 12 85 6 [3,0,1,0,5,0,4,0,0,0,2] [] [] t3730 = true := by
  dsimp only [t3730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9445_ok,t9446_ok,t9447_ok,t9448_ok,t9449_ok,t9450_ok,t9451_ok]
  decide +kernel
def t3729 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3729_ok : checkTreeNode 12 85 6 [3,0,1,5,0,0,4,0,0,0,2] [] [] t3729 = true := by
  decide +kernel
def t3728 : CertTree := (.dual 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1666,p 0x5d321081a294a)] [])
theorem t3728_ok : checkTreeNode 12 85 6 [3,5,1,0,0,0,4,0,0,0,2] [] [] t3728 = true := by
  decide +kernel
def t3727 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3727_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,4,0,0,0,2] [5] [] t3727 = true := by
  decide +kernel
def t1174 : CertTree := (.branch false t3727 [(1,t3728),(3,t3729),(4,t3730),(5,t3731),(7,t3732),(8,t3733),(9,t3734)])
theorem t1174_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,4,0,0,0,2] [] [] t1174 = true := by
  dsimp only [t1174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3727_ok,t3728_ok,t3729_ok,t3730_ok,t3731_ok,t3732_ok,t3733_ok,t3734_ok]
  decide +kernel
end Pure12L85
