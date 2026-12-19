import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8937 : Forces 14 118 9 [1,0,7,0,3,0,5,0,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34119 : Forces 14 118 11 [1,8,7,0,3,0,5,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step34120 : Forces 14 118 11 [1,8,7,10,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step34121 : Forces 14 118 11 [1,8,7,0,3,10,5,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step34122 : Forces 14 118 11 [1,8,7,0,3,0,5,10,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step65175 : Forces 14 118 12 [1,8,7,0,3,0,5,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step65176 : Forces 14 118 12 [1,8,7,11,3,0,5,0,10,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step65177 : Forces 14 118 12 [1,8,7,0,3,11,5,0,10,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step65178 : Forces 14 118 12 [1,8,7,0,3,0,5,11,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step65179 : Forces 14 118 12 [1,8,7,0,3,0,5,0,10,11,0,4,2] [] Required := by
  refine priced 10002 [(323,p 0x366ad435692a520e4c931478c41852082902),(645,p 0x366ad435692a520e4c831468a41852082902),(322,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step65180 : Forces 14 118 12 [1,8,7,0,3,0,5,0,10,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34123 : Forces 14 118 11 [1,8,7,0,3,0,5,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step65175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65176⟩, True.intro⟩, step65177⟩, True.intro⟩, step65178⟩, True.intro⟩, step65179⟩, step65180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65181 : Forces 14 118 12 [1,8,7,0,3,0,5,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65182 : Forces 14 118 12 [1,8,7,11,3,0,5,0,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step65183 : Forces 14 118 12 [1,8,7,0,3,11,5,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step65184 : Forces 14 118 12 [1,8,7,0,3,0,5,11,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step112135 : Forces 14 118 13 [1,8,7,0,3,0,5,0,11,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step112136 : Forces 14 118 13 [1,8,7,12,3,0,5,0,11,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step112137 : Forces 14 118 13 [1,8,7,0,3,12,5,0,11,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step112138 : Forces 14 118 13 [1,8,7,0,3,0,5,12,11,10,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad24c931478a41852082902),(2,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x365ad43c73142908)] ?_
  decide +kernel

theorem step112139 : Forces 14 118 13 [1,8,7,0,3,0,5,0,11,10,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65185 : Forces 14 118 12 [1,8,7,0,3,0,5,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step112135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112136⟩, True.intro⟩, step112137⟩, True.intro⟩, step112138⟩, True.intro⟩, True.intro⟩, step112139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65186 : Forces 14 118 12 [1,8,7,0,3,0,5,0,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34124 : Forces 14 118 11 [1,8,7,0,3,0,5,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65182⟩, True.intro⟩, step65183⟩, True.intro⟩, step65184⟩, step65185⟩, True.intro⟩, step65186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34125 : Forces 14 118 11 [1,8,7,0,3,0,5,0,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18125 : Forces 14 118 10 [1,8,7,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34120⟩, True.intro⟩, step34121⟩, True.intro⟩, step34122⟩, step34123⟩, step34124⟩, step34125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8938 : Forces 14 118 9 [1,8,7,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18125
  decide +kernel

theorem step8939 : Forces 14 118 9 [1,0,7,8,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8940 : Forces 14 118 9 [1,0,7,0,3,8,5,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xdb6daa520e250612828f1c83162882),(834,p 0x6d54d121070e1882)] ?_
  decide +kernel

theorem step18126 : Forces 14 118 10 [1,0,7,0,3,0,5,8,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65187 : Forces 14 118 12 [1,9,7,0,3,0,5,8,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65188 : Forces 14 118 12 [1,9,7,11,3,0,5,8,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65189 : Forces 14 118 12 [1,9,7,0,3,11,5,8,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step65190 : Forces 14 118 12 [1,9,7,0,3,0,5,8,11,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x36d9aa48b520528e4c931478a41852082902),(715,p 0x36b94a48f1cc5162906)] ?_
  decide +kernel

theorem step65191 : Forces 14 118 12 [1,9,7,0,3,0,5,8,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step65192 : Forces 14 118 12 [1,9,7,0,3,0,5,8,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34126 : Forces 14 118 11 [1,9,7,0,3,0,5,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65188⟩, True.intro⟩, step65189⟩, True.intro⟩, True.intro⟩, step65190⟩, step65191⟩, step65192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18127 : Forces 14 118 10 [1,9,7,0,3,0,5,8,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34126
  decide +kernel

theorem step18128 : Forces 14 118 10 [1,0,7,9,3,0,5,8,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18129 : Forces 14 118 10 [1,0,7,0,3,9,5,8,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f1883162882),(2,p 0x1b6d5292812938d1083122082),(2,p 0x36aa64a5010840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18130 : Forces 14 118 10 [1,0,7,0,3,0,5,8,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18131 : Forces 14 118 10 [1,0,7,0,3,0,5,8,0,9,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18132 : Forces 14 118 10 [1,0,7,0,3,0,5,8,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step8941 : Forces 14 118 9 [1,0,7,0,3,0,5,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18127⟩, True.intro⟩, step18128⟩, True.intro⟩, step18129⟩, True.intro⟩, True.intro⟩, step18130⟩, step18131⟩, step18132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8942 : Forces 14 118 9 [1,0,7,0,3,0,5,0,8,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xdb66a925ca41c992628f1883162882),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step8943 : Forces 14 118 9 [1,0,7,0,3,0,5,0,0,8,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0xd9ab51b54a41c990628f1883162882),(392,p 0xd9ab51b54a41c990628d1883162882),(98,p 0xd9ab51b54a41c890628d1883162882),(392,p 0xd9ab51554941c890628b14830e1882),(99,p 0xd9ab5154c841c78e628b10830e1882)] ?_
  decide +kernel

theorem step8944 : Forces 14 118 9 [1,0,7,0,3,0,5,0,0,0,8,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6db5ca41c990628f1883162882),(833,p 0x6d54c941c78e628b14830e1882),(417,p 0x5d34c841c78c628b14830e1882),(416,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step3726 : Forces 14 118 8 [1,0,7,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8938⟩, True.intro⟩, step8939⟩, True.intro⟩, step8940⟩, True.intro⟩, step8941⟩, step8942⟩, step8943⟩, step8944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3727 : Forces 14 118 8 [1,0,0,7,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(138,p 0x1b6db5ca41c99062883106962882),(688,p 0x1b6db5ca41c99062873106962882),(35,p 0x1b6d554941c99062873106962882),(103,p 0x1b6d54c941c99062873106962882),(17,p 0x1b6d54c941c88e62863105962882),(17,p 0x1b6d54c941c88e62863104922082),(17,p 0x36aa699283863184922082)] ?_
  decide +kernel

theorem step3728 : Forces 14 118 8 [1,0,0,0,3,7,5,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(85,p 0x1b6db5ca41c520c29052279e3882),(256,p 0x1b6db5ca41c520c2505226962882),(284,p 0x1b6db5ca41c4a0c21051e6962882),(142,p 0x1b6d54c841c420c21051a38e1882),(966,p 0x6d555121071638e1882)] ?_
  decide +kernel

theorem step8945 : Forces 14 118 9 [1,0,0,0,3,0,5,7,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34127 : Forces 14 118 11 [1,8,0,0,3,0,5,7,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65193 : Forces 14 118 12 [1,8,10,0,3,0,5,7,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65194 : Forces 14 118 12 [1,8,10,11,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65195 : Forces 14 118 12 [1,8,10,0,3,11,5,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step65196 : Forces 14 118 12 [1,8,10,0,3,0,5,7,11,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step65197 : Forces 14 118 12 [1,8,10,0,3,0,5,7,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step149990 : Forces 14 118 14 [1,8,10,0,3,0,5,7,0,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step149991 : Forces 14 118 14 [1,8,10,13,3,0,5,7,0,0,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step149992 : Forces 14 118 14 [1,8,10,0,3,13,5,7,0,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step167919 : Forces 14 118 15 [1,8,10,0,3,0,5,7,13,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step167920 : Forces 14 118 15 [1,8,10,14,3,0,5,7,13,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step167921 : Forces 14 118 15 [1,8,10,0,3,14,5,7,13,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step167922 : Forces 14 118 15 [1,8,10,0,3,0,5,7,13,14,11,4,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step149993 : Forces 14 118 14 [1,8,10,0,3,0,5,7,13,0,11,4,2] [] Required := by
  refine splitGap ?_ step167919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167920⟩, True.intro⟩, step167921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149994 : Forces 14 118 14 [1,8,10,0,3,0,5,7,0,13,11,4,2] [] Required := by
  refine priced 10001 [(588,p 0x5ca4a0524e44831468a41852082902),(1177,p 0x1525281293911cc5162906)] ?_
  decide +kernel

theorem step112140 : Forces 14 118 13 [1,8,10,0,3,0,5,7,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step149990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149991⟩, True.intro⟩, step149992⟩, True.intro⟩, True.intro⟩, step149993⟩, step149994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65198 : Forces 14 118 12 [1,8,10,0,3,0,5,7,0,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step112140
  decide +kernel

theorem step34128 : Forces 14 118 11 [1,8,10,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65194⟩, True.intro⟩, step65195⟩, True.intro⟩, True.intro⟩, step65196⟩, step65197⟩, step65198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34129 : Forces 14 118 11 [1,8,0,10,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6db6cb4a0524e4c9314418834518828c2),(513,p 0x6db6cb4a0524e4c8314398834518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step34130 : Forces 14 118 11 [1,8,0,0,3,10,5,7,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34131 : Forces 14 118 11 [1,8,0,0,3,0,5,7,10,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6db354914a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step34132 : Forces 14 118 11 [1,8,0,0,3,0,5,7,0,10,0,4,2] [] Required := by
  refine priced 10003 [(303,p 0x6cd5a8d96940a49c990628f2c518828c2),(152,p 0x6cd5a8b94940a49c990628f2c518828c2),(454,p 0x6cd5a8b94940a49c890628d2c518828c2),(455,p 0x6cd5a8a94940949c890628b24318818c2)] ?_
  decide +kernel

theorem step65199 : Forces 14 118 12 [1,8,0,0,3,0,5,7,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step149995 : Forces 14 118 14 [1,8,11,0,3,0,5,7,0,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step149996 : Forces 14 118 14 [1,8,11,13,3,0,5,7,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149997 : Forces 14 118 14 [1,8,11,0,3,13,5,7,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step149998 : Forces 14 118 14 [1,8,11,0,3,0,5,7,13,0,10,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step149999 : Forces 14 118 14 [1,8,11,0,3,0,5,7,0,13,10,4,2] [] Required := by
  refine priced 10001 [(588,p 0x5ca4a0524e44831468a41852082902),(1177,p 0x1525281293911cc5162906)] ?_
  decide +kernel

theorem step112141 : Forces 14 118 13 [1,8,11,0,3,0,5,7,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step149995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149996⟩, True.intro⟩, step149997⟩, True.intro⟩, True.intro⟩, step149998⟩, step149999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65200 : Forces 14 118 12 [1,8,11,0,3,0,5,7,0,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step112141
  decide +kernel

theorem step65201 : Forces 14 118 12 [1,8,0,11,3,0,5,7,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step65202 : Forces 14 118 12 [1,8,0,0,3,11,5,7,0,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step65203 : Forces 14 118 12 [1,8,0,0,3,0,5,7,11,0,10,4,2] [] Required := by
  refine priced 10000 [(727,p 0x1b354916a40a51c992628f2c518828c2),(182,p 0xd96a48a520890628d2c518828c2),(364,p 0xb52878e628b24318818c2)] ?_
  decide +kernel

theorem step65204 : Forces 14 118 12 [1,8,0,0,3,0,5,7,0,11,10,4,2] [] Required := by
  refine priced 10003 [(455,p 0xd96940a49c990628f2c518828c2),(454,p 0xb94940a49c890628d2c518828c2),(455,p 0xa92940949c890628b24318818c2)] ?_
  decide +kernel

theorem step34133 : Forces 14 118 11 [1,8,0,0,3,0,5,7,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step65199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65200⟩, step65201⟩, True.intro⟩, step65202⟩, True.intro⟩, True.intro⟩, step65203⟩, step65204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18133 : Forces 14 118 10 [1,8,0,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34128⟩, step34129⟩, True.intro⟩, step34130⟩, True.intro⟩, True.intro⟩, step34131⟩, step34132⟩, step34133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8946 : Forces 14 118 9 [1,8,0,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18133
  decide +kernel

theorem step18134 : Forces 14 118 10 [1,0,8,0,3,0,5,7,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65205 : Forces 14 118 12 [1,9,8,0,3,0,5,7,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65206 : Forces 14 118 12 [1,9,8,11,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65207 : Forces 14 118 12 [1,9,8,0,3,11,5,7,0,0,0,4,2] [] Required := by
  refine priced 9998 [(86,p 0x36db66a502d2714930a49488e41862083102),(345,p 0x36db65a50292712930949488e41862083102),(86,p 0x36db65a50292712930949488c41862083102),(86,p 0x6d95494a03108),(1035,p 0x6d75494a02908)] ?_
  decide +kernel

theorem step65208 : Forces 14 118 12 [1,9,8,0,3,0,5,7,11,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step65209 : Forces 14 118 12 [1,9,8,0,3,0,5,7,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step65210 : Forces 14 118 12 [1,9,8,0,3,0,5,7,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34134 : Forces 14 118 11 [1,9,8,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65206⟩, True.intro⟩, step65207⟩, True.intro⟩, True.intro⟩, step65208⟩, step65209⟩, step65210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18135 : Forces 14 118 10 [1,9,8,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34134
  decide +kernel

theorem step18136 : Forces 14 118 10 [1,0,8,9,3,0,5,7,0,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step18137 : Forces 14 118 10 [1,0,8,0,3,9,5,7,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step18138 : Forces 14 118 10 [1,0,8,0,3,0,5,7,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18139 : Forces 14 118 10 [1,0,8,0,3,0,5,7,0,9,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18140 : Forces 14 118 10 [1,0,8,0,3,0,5,7,0,0,9,4,2] [] Required := by
  refine priced 10000 [(339,p 0x36d9a940c49c99262911c83162882),(932,p 0x36a92940949c890628b1483122082),(254,p 0x1525290a1082),(594,p 0x25290a1082)] ?_
  decide +kernel

theorem step8947 : Forces 14 118 9 [1,0,8,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18135⟩, True.intro⟩, step18136⟩, True.intro⟩, step18137⟩, True.intro⟩, True.intro⟩, step18138⟩, step18139⟩, step18140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8948 : Forces 14 118 9 [1,0,0,8,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xdb6d96940a49c99062873106962882),(121,p 0xdb6a92940949c89062873106962882),(120,p 0x36aa64a503c631438e1882)] ?_
  decide +kernel

theorem step8949 : Forces 14 118 9 [1,0,0,0,3,8,5,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8950 : Forces 14 118 9 [1,0,0,0,3,0,5,7,8,0,0,4,2] [] Required := by
  refine priced 5002 [(345,p 0xdb66a92354816a39324c5227962882),(172,p 0xd94a50f18c51648e1882)] ?_
  decide +kernel

theorem step8951 : Forces 14 118 9 [1,0,0,0,3,0,5,7,0,8,0,4,2] [] Required := by
  refine priced 10000 [(513,p 0xd9ab51b2d2814939320c51e6962882),(256,p 0xd9ab517292814939120c51a5962882),(513,p 0xd9ab515292812939120c51658e1882)] ?_
  decide +kernel

theorem step8952 : Forces 14 118 9 [1,0,0,0,3,0,5,7,0,0,8,4,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step3729 : Forces 14 118 8 [1,0,0,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8946⟩, step8947⟩, step8948⟩, True.intro⟩, step8949⟩, True.intro⟩, True.intro⟩, step8950⟩, step8951⟩, step8952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3730 : Forces 14 118 8 [1,0,0,0,3,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 9997 [(476,p 0x1b6cd524b94839324c51e6962882),(476,p 0x1b6cd524a94839324c51e5962882),(953,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step3731 : Forces 14 118 8 [1,0,0,0,3,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a94839320c51e5962882),(417,p 0x1b356a2a992839120c51658e1882),(417,p 0x38a1082)] ?_
  decide +kernel

theorem step8953 : Forces 14 118 9 [1,0,0,0,3,0,5,0,0,0,7,4,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839320c51e6962882),(2,p 0xdaaa9283911cc51a4922082),(2,p 0xaa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34135 : Forces 14 118 11 [1,8,0,0,3,0,5,0,0,0,7,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34136 : Forces 14 118 11 [1,8,10,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0x36daa4a0e44831478a41852082902),(1,p 0xdaa992838f1cc5162906),(1,p 0x2e9a6420e3c73142908),(2,p 0x264210)] ?_
  decide +kernel

theorem step34137 : Forces 14 118 11 [1,8,0,10,3,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 10 13 13 ?_
  decide +kernel

theorem step34138 : Forces 14 118 11 [1,8,0,0,3,10,5,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step34139 : Forces 14 118 11 [1,8,0,0,3,0,5,10,0,0,7,4,2] [] Required := by
  refine priced 10000 [(1333,p 0x36a92940949c78e628b24318818c2),(667,p 0x174c94a078e628b1c318818c2),(2000,p 0x2a4a5218c61618c6),(667,p 0x25291218c6)] ?_
  decide +kernel

theorem step112142 : Forces 14 118 13 [1,8,0,0,3,0,5,0,10,0,7,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step112143 : Forces 14 118 13 [1,8,12,0,3,0,5,0,10,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b35492a4a0e44831478a41852082902),(1,p 0x6ca524992838f1cc5162906),(1,p 0x2d4a26420e3c73142908),(2,p 0x4210)] ?_
  decide +kernel

theorem step112144 : Forces 14 118 13 [1,8,0,12,3,0,5,0,10,0,7,4,2] [] Required := by
  refine priced 10000 [(1071,p 0x1b35492a4a0e44831439882c518828c2),(358,p 0x294a22420e3c731418c6)] ?_
  decide +kernel

theorem step112145 : Forces 14 118 13 [1,8,0,0,3,12,5,0,10,0,7,4,2] [] Required := by
  refine priced 10004 [(250,p 0x1b35492e520e250612828f34518828c2),(313,p 0x1b35492e520e250612828f2c518828c2),(250,p 0x1b35492a4a0e250610828f2c518828c2),(187,p 0x6ca524990838b1c318818c2),(625,p 0xa528890838b1c318818c2)] ?_
  decide +kernel

theorem step167923 : Forces 14 118 15 [1,8,0,0,3,0,5,12,10,0,7,4,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step167924 : Forces 14 118 15 [1,8,14,0,3,0,5,12,10,0,7,4,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step167925 : Forces 14 118 15 [1,8,0,14,3,0,5,12,10,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step167926 : Forces 14 118 15 [1,8,0,0,3,14,5,12,10,0,7,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step167927 : Forces 14 118 15 [1,8,0,0,3,0,5,12,10,14,7,4,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step150000 : Forces 14 118 14 [1,8,0,0,3,0,5,12,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step167923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167924⟩, step167925⟩, True.intro⟩, step167926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112146 : Forces 14 118 13 [1,8,0,0,3,0,5,12,10,0,7,4,2] [] Required := by
  refine advance 10 13 ?_ step150000
  decide +kernel

theorem step112147 : Forces 14 118 13 [1,8,0,0,3,0,5,0,10,12,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step65211 : Forces 14 118 12 [1,8,0,0,3,0,5,0,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step112142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112143⟩, step112144⟩, True.intro⟩, step112145⟩, True.intro⟩, step112146⟩, True.intro⟩, step112147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34140 : Forces 14 118 11 [1,8,0,0,3,0,5,0,10,0,7,4,2] [] Required := by
  refine advance 10 12 ?_ step65211
  decide +kernel

theorem step34141 : Forces 14 118 11 [1,8,0,0,3,0,5,0,0,10,7,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18141 : Forces 14 118 10 [1,8,0,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step34135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34136⟩, step34137⟩, True.intro⟩, step34138⟩, True.intro⟩, step34139⟩, step34140⟩, step34141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8954 : Forces 14 118 9 [1,8,0,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step18141
  decide +kernel

theorem step8955 : Forces 14 118 9 [1,0,8,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6db5ca41c990628f1883162882),(833,p 0x6d54c941c78e628b14830e1882),(417,p 0x5d34c841c78c628b14830e1882),(416,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step8956 : Forces 14 118 9 [1,0,0,8,3,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step8957 : Forces 14 118 9 [1,0,0,0,3,8,5,0,0,0,7,4,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step8958 : Forces 14 118 9 [1,0,0,0,3,0,5,8,0,0,7,4,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step8959 : Forces 14 118 9 [1,0,0,0,3,0,5,0,8,0,7,4,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524b94839324c51e6962882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step8960 : Forces 14 118 9 [1,0,0,0,3,0,5,0,0,8,7,4,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step3732 : Forces 14 118 8 [1,0,0,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step8953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8954⟩, step8955⟩, step8956⟩, True.intro⟩, step8957⟩, True.intro⟩, step8958⟩, step8959⟩, step8960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3733 : Forces 14 118 8 [1,0,0,0,3,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
