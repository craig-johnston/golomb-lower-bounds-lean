import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9563 : Forces 14 118 9 [1,0,7,0,5,0,3,0,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35295 : Forces 14 118 11 [1,8,7,0,5,0,3,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step35296 : Forces 14 118 11 [1,8,7,10,5,0,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step35297 : Forces 14 118 11 [1,8,7,0,5,10,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step67131 : Forces 14 118 12 [1,8,7,0,5,0,3,10,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step67132 : Forces 14 118 12 [1,8,7,11,5,0,3,10,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step67133 : Forces 14 118 12 [1,8,7,0,5,11,3,10,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step113705 : Forces 14 118 13 [1,8,7,0,5,0,3,10,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step113706 : Forces 14 118 13 [1,8,7,12,5,0,3,10,11,0,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step113707 : Forces 14 118 13 [1,8,7,0,5,12,3,10,11,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step113708 : Forces 14 118 13 [1,8,7,0,5,0,3,10,11,12,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad24c931478a41852082902),(1,p 0x6cd5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step113709 : Forces 14 118 13 [1,8,7,0,5,0,3,10,11,0,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67134 : Forces 14 118 12 [1,8,7,0,5,0,3,10,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step113705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113706⟩, True.intro⟩, step113707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113708⟩, step113709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67135 : Forces 14 118 12 [1,8,7,0,5,0,3,10,0,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step67136 : Forces 14 118 12 [1,8,7,0,5,0,3,10,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35298 : Forces 14 118 11 [1,8,7,0,5,0,3,10,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step67131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67132⟩, True.intro⟩, step67133⟩, True.intro⟩, True.intro⟩, step67134⟩, step67135⟩, step67136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35299 : Forces 14 118 11 [1,8,7,0,5,0,3,0,10,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c831478a41852082902),(1,p 0x1b5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step67137 : Forces 14 118 12 [1,8,7,0,5,0,3,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67138 : Forces 14 118 12 [1,8,7,11,5,0,3,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step67139 : Forces 14 118 12 [1,8,7,0,5,11,3,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step113710 : Forces 14 118 13 [1,8,7,0,5,0,3,11,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113711 : Forces 14 118 13 [1,8,7,12,5,0,3,11,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step113712 : Forces 14 118 13 [1,8,7,0,5,12,3,11,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step113713 : Forces 14 118 13 [1,8,7,0,5,0,3,11,12,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad24c931478a41852082902),(1,p 0x6cd5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step113714 : Forces 14 118 13 [1,8,7,0,5,0,3,11,0,10,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67140 : Forces 14 118 12 [1,8,7,0,5,0,3,11,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step113710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113711⟩, True.intro⟩, step113712⟩, True.intro⟩, True.intro⟩, step113713⟩, True.intro⟩, step113714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67141 : Forces 14 118 12 [1,8,7,0,5,0,3,0,11,10,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x366ad435692a520e4c831478a41852082902),(455,p 0x1b2d6a264a0e3c73142908)] ?_
  decide +kernel

theorem step67142 : Forces 14 118 12 [1,8,7,0,5,0,3,0,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35300 : Forces 14 118 11 [1,8,7,0,5,0,3,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step67137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67138⟩, True.intro⟩, step67139⟩, True.intro⟩, step67140⟩, step67141⟩, True.intro⟩, step67142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35301 : Forces 14 118 11 [1,8,7,0,5,0,3,0,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18696 : Forces 14 118 10 [1,8,7,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35296⟩, True.intro⟩, step35297⟩, True.intro⟩, step35298⟩, step35299⟩, step35300⟩, step35301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9564 : Forces 14 118 9 [1,8,7,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18696
  decide +kernel

theorem step9565 : Forces 14 118 9 [1,0,7,8,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step9566 : Forces 14 118 9 [1,0,7,0,5,8,3,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(44,p 0xdb6daa520e290614829120831e3882),(71,p 0xdb6daa520e290612828f1c831e3882),(417,p 0xdb6daa520e290612828f1c83162882),(71,p 0xdb6daa520e250610828f1c83162882),(9,p 0x6db553210710830b14830e1882),(496,p 0x6d9553210710830b10830e1882),(9,p 0x6d9551210710830b10830e1882),(665,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step9567 : Forces 14 118 9 [1,0,7,0,5,0,3,8,0,0,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0xdb6c94940a49c990628d1483162882),(555,p 0xdb6a94940949c890628b1483122082),(556,p 0xdaea92940949c78e628b10830e1882)] ?_
  decide +kernel

theorem step9568 : Forces 14 118 9 [1,0,7,0,5,0,3,0,8,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step9569 : Forces 14 118 9 [1,0,7,0,5,0,3,0,0,8,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab51b54a41c990628f1883162882),(185,p 0xd9ab51b54a41c990628d1483162882),(185,p 0xd9ab51554a41c890628b1483122082),(370,p 0xd9ab5154c941c88e628b10830e1882)] ?_
  decide +kernel

theorem step9570 : Forces 14 118 9 [1,0,7,0,5,0,3,0,0,0,8,4,2] [] Required := by
  refine priced 10003 [(455,p 0x6db5ca41c990628f1883162882),(454,p 0x6d54c941c78e628b14830e1882),(455,p 0x6534c941c78e628b14830e1882),(454,p 0x6534c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step4030 : Forces 14 118 8 [1,0,7,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9564⟩, True.intro⟩, step9565⟩, True.intro⟩, step9566⟩, True.intro⟩, step9567⟩, step9568⟩, step9569⟩, step9570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4031 : Forces 14 118 8 [1,0,0,7,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(169,p 0x1b6db5ca41c99062883106962882),(594,p 0x1b6db5ca41c99062873106962882),(169,p 0x1b6d754941c99062873105962882),(85,p 0x1b6d54c941c89062873105962882),(85,p 0x1ab59344841c38a1082)] ?_
  decide +kernel

theorem step4032 : Forces 14 118 8 [1,0,0,0,5,7,3,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(85,p 0x1b6db5ca41c520c29052279e3882),(256,p 0x1b6db5ca41c520c2505226962882),(284,p 0x1b6db5ca41c4a0c21051e6962882),(142,p 0x1b6d54c841c420c21051a38e1882),(966,p 0x6d555121071638e1882)] ?_
  decide +kernel

theorem step9571 : Forces 14 118 9 [1,0,0,0,5,0,3,7,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step67143 : Forces 14 118 12 [1,8,0,0,5,0,3,7,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113715 : Forces 14 118 13 [1,8,11,0,5,0,3,7,0,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step113716 : Forces 14 118 13 [1,8,11,12,5,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step113717 : Forces 14 118 13 [1,8,11,0,5,12,3,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step113718 : Forces 14 118 13 [1,8,11,0,5,0,3,7,12,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step113719 : Forces 14 118 13 [1,8,11,0,5,0,3,7,0,12,0,4,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad45ca4a0524e4c831478a41852082902),(794,p 0x366ad45ca4a0524e44831458a41842082102),(159,p 0xd9ab515252812939120c5162106)] ?_
  decide +kernel

theorem step150740 : Forces 14 118 14 [1,8,11,0,5,0,3,7,0,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step150741 : Forces 14 118 14 [1,8,11,13,5,0,3,7,0,0,12,4,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step150742 : Forces 14 118 14 [1,8,11,0,5,13,3,7,0,0,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step150743 : Forces 14 118 14 [1,8,11,0,5,0,3,7,13,0,12,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step150744 : Forces 14 118 14 [1,8,11,0,5,0,3,7,0,13,12,4,2] [] Required := by
  refine priced 6 [(1,p 0x54a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step113720 : Forces 14 118 13 [1,8,11,0,5,0,3,7,0,0,12,4,2] [] Required := by
  refine splitGap ?_ step150740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150741⟩, True.intro⟩, step150742⟩, True.intro⟩, True.intro⟩, step150743⟩, step150744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67144 : Forces 14 118 12 [1,8,11,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step113715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113716⟩, True.intro⟩, step113717⟩, True.intro⟩, True.intro⟩, step113718⟩, step113719⟩, step113720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67145 : Forces 14 118 12 [1,8,0,11,5,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step67146 : Forces 14 118 12 [1,8,0,0,5,11,3,7,0,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x36db65250292712930f2c518828c2),(357,p 0x1b655252812938b24418820c2),(358,p 0x1b655252812938b24318818c2)] ?_
  decide +kernel

theorem step67147 : Forces 14 118 12 [1,8,0,0,5,0,3,7,11,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x6db354916a40a51c99262912c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step67148 : Forces 14 118 12 [1,8,0,0,5,0,3,7,0,11,0,4,2] [] Required := by
  refine priced 9998 [(55,p 0x6cd5a8d9a940d49ca94629144718838c2),(277,p 0x6cd5a8d96940a49c990628f2c518828c2),(291,p 0x6cd5a8c94940a49c890628f2c518828c2),(430,p 0x6cd5a8a94940a49c890628b2c418820c2),(249,p 0x6cd5a8a92940949c890628b24318818c2)] ?_
  decide +kernel

theorem step113721 : Forces 14 118 13 [1,8,0,0,5,0,3,7,0,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150745 : Forces 14 118 14 [1,8,12,0,5,0,3,7,0,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step150746 : Forces 14 118 14 [1,8,12,13,5,0,3,7,0,0,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b5ca4a0524e4c83143988),(1,p 0x1b5ca4a0524e4483143188)] ?_
  decide +kernel

theorem step150747 : Forces 14 118 14 [1,8,12,0,5,13,3,7,0,0,11,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step150748 : Forces 14 118 14 [1,8,12,0,5,0,3,7,13,0,11,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step150749 : Forces 14 118 14 [1,8,12,0,5,0,3,7,0,13,11,4,2] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e4c831478a41852082902),(1053,p 0x1525281293911cc5162906)] ?_
  decide +kernel

theorem step113722 : Forces 14 118 13 [1,8,12,0,5,0,3,7,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step150745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150746⟩, True.intro⟩, step150747⟩, True.intro⟩, True.intro⟩, step150748⟩, step150749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113723 : Forces 14 118 13 [1,8,0,12,5,0,3,7,0,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step113724 : Forces 14 118 13 [1,8,0,0,5,12,3,7,0,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step113725 : Forces 14 118 13 [1,8,0,0,5,0,3,7,12,0,11,4,2] [] Required := by
  refine priced 5001 [(278,p 0x1b354916a40b51c992628f2c518828c2),(185,p 0x1b2d4914a40a51c990628f2c518828c2),(185,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step113726 : Forces 14 118 13 [1,8,0,0,5,0,3,7,0,12,11,4,2] [] Required := by
  refine priced 9999 [(339,p 0xd96940b49c992628f2c518828c2),(508,p 0xb94940a49c890628f2c518828c2),(509,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step67149 : Forces 14 118 12 [1,8,0,0,5,0,3,7,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step113721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113722⟩, step113723⟩, True.intro⟩, step113724⟩, True.intro⟩, True.intro⟩, step113725⟩, step113726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35302 : Forces 14 118 11 [1,8,0,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step67143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67144⟩, step67145⟩, True.intro⟩, step67146⟩, True.intro⟩, True.intro⟩, step67147⟩, step67148⟩, step67149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18697 : Forces 14 118 10 [1,8,0,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step35302
  decide +kernel

theorem step9572 : Forces 14 118 9 [1,8,0,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18697
  decide +kernel

theorem step9573 : Forces 14 118 9 [1,0,8,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0xdb6c94940a49c990628d1483162882),(555,p 0xdb6a94940949c890628b1483122082),(556,p 0xdaea92940949c78e628b10830e1882)] ?_
  decide +kernel

theorem step9574 : Forces 14 118 9 [1,0,0,8,5,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6d96940a49c99062873106962882),(139,p 0xdb6a92940949c89062873105962882),(139,p 0x36aa64a503c631438e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step9575 : Forces 14 118 9 [1,0,0,0,5,8,3,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step9576 : Forces 14 118 9 [1,0,0,0,5,0,3,7,8,0,0,4,2] [] Required := by
  refine priced 10004 [(870,p 0xdb66a922d4814a39320c51e6962882),(434,p 0xd94a50f18c51238e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step9577 : Forces 14 118 9 [1,0,0,0,5,0,3,7,0,8,0,4,2] [] Required := by
  refine priced 10002 [(142,p 0xd9ab51b35281a939524c5227962882),(257,p 0xd9ab51b312816939320c51e5962882),(456,p 0xd9ab515292814939120c51e5962882),(342,p 0xd9ab515252812939120c51648e1882),(897,p 0xa1082)] ?_
  decide +kernel

theorem step9578 : Forces 14 118 9 [1,0,0,0,5,0,3,7,0,0,8,4,2] [] Required := by
  refine priced 10001 [(95,p 0x6db35281a939524c5227962882),(286,p 0x6db312816939324c5227962882),(95,p 0x6db312816939324c5226962882),(95,p 0x6db2d2814939320c51e6962882),(477,p 0x6d5252812939120c5165922082),(571,p 0x38a1082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step4033 : Forces 14 118 8 [1,0,0,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9572⟩, step9573⟩, step9574⟩, True.intro⟩, step9575⟩, True.intro⟩, True.intro⟩, step9576⟩, step9577⟩, step9578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4034 : Forces 14 118 8 [1,0,0,0,5,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 9997 [(476,p 0x1b6cd524b94839324c51e6962882),(476,p 0x1b6cd524a94839324c51e5962882),(953,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step4035 : Forces 14 118 8 [1,0,0,0,5,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a94839320c51e5962882),(417,p 0x1b356a2a992839120c51658e1882),(417,p 0x38a1082)] ?_
  decide +kernel

theorem step9579 : Forces 14 118 9 [1,0,0,0,5,0,3,0,0,0,7,4,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839320c51e6962882),(2,p 0xdaaa9283911cc51a4922082),(2,p 0xaa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35303 : Forces 14 118 11 [1,8,0,0,5,0,3,0,0,0,7,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35304 : Forces 14 118 11 [1,8,10,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x36ba64a0e44731458a41842082102),(1428,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step35305 : Forces 14 118 11 [1,8,0,10,5,0,3,0,0,0,7,4,2] [] Required := by
  refine priced 10002 [(417,p 0x36dae520e4c831439882c518828c2),(416,p 0x36ba64a0e44731439882c418820c2),(417,p 0x36ba64a0e44731431882c418820c2),(417,p 0xaa6890838731818c6),(833,p 0x264210)] ?_
  decide +kernel

theorem step35306 : Forces 14 118 11 [1,8,0,0,5,10,3,0,0,0,7,4,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step35307 : Forces 14 118 11 [1,8,0,0,5,0,3,10,0,0,7,4,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step35308 : Forces 14 118 11 [1,8,0,0,5,0,3,0,10,0,7,4,2] [] Required := by
  refine priced 25 [(2,p 0x366a9254a41c990628f2c518828c2),(1,p 0x3252924c941c78e628b24318818c2),(1,p 0x52944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step35309 : Forces 14 118 11 [1,8,0,0,5,0,3,0,0,10,7,4,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18698 : Forces 14 118 10 [1,8,0,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step35303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35304⟩, step35305⟩, True.intro⟩, step35306⟩, True.intro⟩, step35307⟩, step35308⟩, step35309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9580 : Forces 14 118 9 [1,8,0,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step18698
  decide +kernel

theorem step9581 : Forces 14 118 9 [1,0,8,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine priced 10003 [(455,p 0x6db5ca41c990628f1883162882),(454,p 0x6d54c941c78e628b14830e1882),(455,p 0x6534c941c78e628b14830e1882),(454,p 0x6534c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step9582 : Forces 14 118 9 [1,0,0,8,5,0,3,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 10 13 13 ?_
  decide +kernel

theorem step9583 : Forces 14 118 9 [1,0,0,0,5,8,3,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step9584 : Forces 14 118 9 [1,0,0,0,5,0,3,8,0,0,7,4,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step9585 : Forces 14 118 9 [1,0,0,0,5,0,3,0,8,0,7,4,2] [] Required := by
  refine priced 10002 [(435,p 0x6cd524b94839324c51e5962882),(435,p 0x6cd524a92839320c51e5962882),(434,p 0x5ca524992838f1cc51648e1882),(435,p 0x38a1082)] ?_
  decide +kernel

theorem step9586 : Forces 14 118 9 [1,0,0,0,5,0,3,0,0,8,7,4,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4036 : Forces 14 118 8 [1,0,0,0,5,0,3,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step9579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9580⟩, step9581⟩, step9582⟩, True.intro⟩, step9583⟩, True.intro⟩, step9584⟩, step9585⟩, step9586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step954 : Forces 14 118 6 [1,0,0,0,0,5,3,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(182,p 0x36db6a94838a41889e7962882),(363,p 0x36db6a94838941889e6922082),(182,p 0x36db2a92838941889e5922082),(364,p 0x36daa992838941879a4922082),(182,p 0x36baa990838841879648e1882),(182,p 0x36baa890838841879248e1882),(181,p 0x94a438a1082),(637,p 0xa1082)] ?_
  decide +kernel

theorem step4037 : Forces 14 118 8 [1,0,0,0,0,0,3,5,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5029272689e6962882),(2,p 0x36daa525025272279a4922082),(2,p 0x1b55325281e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4038 : Forces 14 118 8 [1,7,0,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step4039 : Forces 14 118 8 [1,0,7,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(52,p 0x1b6db2d281493934cf1883162882),(655,p 0x1b6d7292814939344b1483122082),(248,p 0x1b6d5292812939144b1483122082),(92,p 0x1b6d529281293913cb1483122082),(210,p 0x1b6d525281293913cb1483122082),(248,p 0x1b5d525281293913cb1483122082),(92,p 0x1b5d5252812939134b1483122082),(78,p 0x1b553252812938f34910830e1882)] ?_
  decide +kernel

theorem step4040 : Forces 14 118 8 [1,0,0,7,0,0,3,5,0,0,0,4,2] [] Required := by
  refine priced 303 [(11,p 0x1b6db2d281493934482905962882),(10,p 0x1b6d929281493934472905962882),(4,p 0x1b6d729281493934472905922082),(8,p 0x1b6d525281293913c52904922082),(1,p 0x1b65525281293912c52904922082),(8,p 0x1b5d325281293912c529048e1882)] ?_
  decide +kernel

theorem step4041 : Forces 14 118 8 [1,0,0,0,7,0,3,5,0,0,0,4,2] [] Required := by
  refine priced 10005 [(363,p 0x1b6db352818939324c5227962882),(155,p 0x1b6d5292814939320c51a5962882),(130,p 0x1b6d5292814939120c5165922082),(440,p 0x1b6d5252812939120c5165922082),(104,p 0x1b5d525281293911cc51648e1882),(52,p 0x6d54c94a04a4e1cc61648e1882),(906,p 0xa1082)] ?_
  decide +kernel

theorem step4042 : Forces 14 118 8 [1,0,0,0,0,7,3,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(189,p 0x1b6db292814938949889e5962882),(377,p 0x1b6d9292814938949889e5962882),(189,p 0x1b6d9292814938949879e5922082),(94,p 0xdb6a92940949c7964922082),(189,p 0xdb2a92940949c7964922082),(377,p 0xdb2a92940949c79648e1882),(94,p 0xdaea92940949c79648e1882),(378,p 0xa1082)] ?_
  decide +kernel

theorem step4043 : Forces 14 118 8 [1,0,0,0,0,0,3,5,7,0,0,4,2] [] Required := by
  refine priced 10003 [(215,p 0x1b6cd5246a90354736aaa9a64882),(268,p 0x1b6cd5246a9035472a9a26962882),(10,p 0x6d529492269248e1882),(3,p 0x6d529492259248e1882),(10,p 0x1b294a1e59248e1882),(671,p 0x6ca52859248e1882),(10,p 0x6ca52859238e1882),(800,p 0xa1082)] ?_
  decide +kernel

theorem step4044 : Forces 14 118 8 [1,0,0,0,0,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(46,p 0x1b356a366a5035272aaa289a3082),(139,p 0x1b356a366a5035272a9a27962882),(602,p 0x1b356a2a525029272289a5922082),(602,p 0x1b356a2a52502527227964922082),(602,p 0xa1082)] ?_
  decide +kernel

theorem step4045 : Forces 14 118 8 [1,0,0,0,0,0,3,5,0,0,7,4,2] [] Required := by
  refine priced 10003 [(306,p 0xdb66a5035272a9a28962882),(61,p 0xdae525029272689e5922082),(474,p 0xdaa525025272279a4922082),(122,p 0xdaa4a5025272269648e1882),(260,p 0xba64a5025272269648e1882),(123,p 0xba64a5025272269238e1882),(45,p 0xb52859238a1082),(1071,p 0x59238a1082),(46,p 0x529438a1082)] ?_
  decide +kernel

theorem step1838 : Forces 14 118 7 [1,0,0,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step4037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4038⟩, step4039⟩, step4040⟩, step4041⟩, step4042⟩, True.intro⟩, True.intro⟩, step4043⟩, step4044⟩, step4045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step955 : Forces 14 118 6 [1,0,0,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 11 13 ?_ step1838
  decide +kernel

theorem step4046 : Forces 14 118 8 [1,0,0,0,0,0,3,0,5,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
