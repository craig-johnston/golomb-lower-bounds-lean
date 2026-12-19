import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6253 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24887 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24888 : Forces 14 118 11 [1,8,7,10,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step24889 : Forces 14 118 11 [1,8,7,0,4,10,6,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step24890 : Forces 14 118 11 [1,8,7,0,4,0,6,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step46178 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46179 : Forces 14 118 12 [1,8,7,11,4,0,6,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step46180 : Forces 14 118 12 [1,8,7,0,4,11,6,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84795 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84796 : Forces 14 118 13 [1,8,7,12,4,0,6,11,10,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step84797 : Forces 14 118 13 [1,8,7,0,4,12,6,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84798 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,12,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x6cd5a86ad24c931478c41852082902),(385,p 0x6cd5a86ad24c831468a41852082902),(128,p 0x6ad63c73142108)] ?_
  decide +kernel

theorem step84799 : Forces 14 118 13 [1,8,7,0,4,0,6,11,10,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46181 : Forces 14 118 12 [1,8,7,0,4,0,6,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84796⟩, True.intro⟩, step84797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84798⟩, step84799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46182 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,11,0,2,3] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692a520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b316a264a0e3c73142908)] ?_
  decide +kernel

theorem step46183 : Forces 14 118 12 [1,8,7,0,4,0,6,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24891 : Forces 14 118 11 [1,8,7,0,4,0,6,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46179⟩, True.intro⟩, step46180⟩, True.intro⟩, step46181⟩, True.intro⟩, step46182⟩, step46183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46184 : Forces 14 118 12 [1,8,7,0,4,0,6,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46185 : Forces 14 118 12 [1,8,7,11,4,0,6,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step46186 : Forces 14 118 12 [1,8,7,0,4,11,6,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84800 : Forces 14 118 13 [1,8,7,0,4,0,6,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84801 : Forces 14 118 13 [1,8,7,12,4,0,6,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84802 : Forces 14 118 13 [1,8,7,0,4,12,6,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131976 : Forces 14 118 14 [1,8,7,0,4,0,6,11,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131977 : Forces 14 118 14 [1,8,7,13,4,0,6,11,12,10,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step131978 : Forces 14 118 14 [1,8,7,0,4,13,6,11,12,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step131979 : Forces 14 118 14 [1,8,7,0,4,0,6,11,12,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84803 : Forces 14 118 13 [1,8,7,0,4,0,6,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131977⟩, True.intro⟩, step131978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84804 : Forces 14 118 13 [1,8,7,0,4,0,6,11,0,10,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46187 : Forces 14 118 12 [1,8,7,0,4,0,6,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84801⟩, True.intro⟩, step84802⟩, True.intro⟩, True.intro⟩, step84803⟩, True.intro⟩, step84804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46188 : Forces 14 118 12 [1,8,7,0,4,0,6,0,11,10,0,2,3] [] Required := by
  refine priced 9999 [(333,p 0x366ad435692a520e4c831478c41852082902),(667,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step46189 : Forces 14 118 12 [1,8,7,0,4,0,6,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24892 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46185⟩, True.intro⟩, step46186⟩, True.intro⟩, step46187⟩, step46188⟩, True.intro⟩, step46189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24893 : Forces 14 118 11 [1,8,7,0,4,0,6,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13207 : Forces 14 118 10 [1,8,7,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24888⟩, True.intro⟩, step24889⟩, True.intro⟩, step24890⟩, step24891⟩, step24892⟩, step24893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6254 : Forces 14 118 9 [1,8,7,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13207
  decide +kernel

theorem step6255 : Forces 14 118 9 [1,0,7,8,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6256 : Forces 14 118 9 [1,0,7,0,4,8,6,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step13208 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step46190 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46191 : Forces 14 118 12 [1,9,7,11,4,0,6,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46192 : Forces 14 118 12 [1,9,7,0,4,11,6,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step84805 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84806 : Forces 14 118 13 [1,9,7,12,4,0,6,8,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step84807 : Forces 14 118 13 [1,9,7,0,4,12,6,8,11,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step84808 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,12,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x6cd5a86ad24c931478c41852082902),(385,p 0x6cd5a86ad24c831468a41852082902),(128,p 0x6ad63c73142108)] ?_
  decide +kernel

theorem step84809 : Forces 14 118 13 [1,9,7,0,4,0,6,8,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46193 : Forces 14 118 12 [1,9,7,0,4,0,6,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84806⟩, True.intro⟩, step84807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84808⟩, step84809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46194 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,11,0,2,3] [] Required := by
  refine priced 73 [(6,p 0x366ad464a4a0524e4c831468a41852082902),(1,p 0x366ad454a4a04a4e44831468a41842082102),(2,p 0xd9ab515292812939120c5162906),(1,p 0xd9ab515252812939120c5162906)] ?_
  decide +kernel

theorem step46195 : Forces 14 118 12 [1,9,7,0,4,0,6,8,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24894 : Forces 14 118 11 [1,9,7,0,4,0,6,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46191⟩, True.intro⟩, step46192⟩, True.intro⟩, True.intro⟩, step46193⟩, step46194⟩, step46195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13209 : Forces 14 118 10 [1,9,7,0,4,0,6,8,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step24894
  decide +kernel

theorem step13210 : Forces 14 118 10 [1,0,7,9,4,0,6,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13211 : Forces 14 118 10 [1,0,7,0,4,9,6,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f1883162882),(2,p 0x1b6d5292812938d1083122082),(2,p 0x36aa64a5010840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13212 : Forces 14 118 10 [1,0,7,0,4,0,6,8,9,0,0,2,3] [] Required := by
  refine priced 10000 [(45,p 0x6db354918a40a51c99262911c831a3082),(717,p 0x6db354918a40a51c992628f1883162882),(45,p 0x6db354914a40a51c992628f1883162882),(135,p 0x6ca52878c628b10830e1882),(134,p 0x6ca52868c628b10830e1882),(135,p 0x1b294a1a318a10840e1882)] ?_
  decide +kernel

theorem step13213 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,9,0,2,3] [] Required := by
  refine priced 9999 [(660,p 0x6cd5a8d96940a49c990628f1883162882),(95,p 0x6cd5a8a94940a49c890628d1483162882),(377,p 0x6cd5a8a94940949c890628b14830e1882),(94,p 0x366ad45494a088e628b14830e1882)] ?_
  decide +kernel

theorem step13214 : Forces 14 118 10 [1,0,7,0,4,0,6,8,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step6257 : Forces 14 118 9 [1,0,7,0,4,0,6,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13209⟩, True.intro⟩, step13210⟩, True.intro⟩, step13211⟩, True.intro⟩, True.intro⟩, step13212⟩, step13213⟩, step13214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6258 : Forces 14 118 9 [1,0,7,0,4,0,6,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xdb66a925ca41c992628f1883162882),(666,p 0xdb252924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step6259 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6260 : Forces 14 118 9 [1,0,7,0,4,0,6,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(57,p 0x6db5ca41c990628f1c83162882),(57,p 0x6db54a41c890628f1883162882),(170,p 0x6db54a41c890628d1483162882),(57,p 0x6d94c941c890628d1483162882),(625,p 0x6d54c941c78e628b14830e1882),(568,p 0x6534c941c78e628b14830e1882),(625,p 0x6534c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step2658 : Forces 14 118 8 [1,0,7,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6254⟩, True.intro⟩, step6255⟩, True.intro⟩, step6256⟩, True.intro⟩, step6257⟩, step6258⟩, step6259⟩, step6260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2659 : Forces 14 118 8 [1,0,0,7,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db6ca41c992628831079a3082),(233,p 0x1b6db5ca41c99062883106962882),(407,p 0x1b6db5ca41c99062873106962882),(73,p 0x1b6db54941c89062873106962882),(160,p 0x1b6d754941c89062873105962882),(73,p 0x1b6d754941c88e62873105962882),(102,p 0x36aa6990838631848a1082),(58,p 0xd5ac9a2420e18c60a1082),(102,p 0x356b26421018c60a1082)] ?_
  decide +kernel

theorem step2660 : Forces 14 118 8 [1,0,0,0,4,7,6,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(31,p 0x1b6db54a41c520c25052279a3082),(719,p 0x1b6db54a41c4a0c25051e6962882),(313,p 0x1b6d54c841c420c21051a48e1882),(124,p 0x6d755321071238e1882),(126,p 0x6d755121071238e1882),(124,p 0x6d54d121071238e1882),(32,p 0x5494a438a1082)] ?_
  decide +kernel

theorem step6261 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24895 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46196 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46197 : Forces 14 118 12 [1,8,10,11,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46198 : Forces 14 118 12 [1,8,10,0,4,11,6,7,0,0,0,2,3] [] Required := by
  refine priced 10003 [(435,p 0x36db66250292714930949488e41862083102),(1739,p 0x6d54c94a02908),(2609,p 0x5294)] ?_
  decide +kernel

theorem step46199 : Forces 14 118 12 [1,8,10,0,4,0,6,7,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step46200 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,11,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e4c831468a41852082902),(357,p 0x366ad454a4a04a4e44831458a41842082102),(358,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step46201 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24896 : Forces 14 118 11 [1,8,10,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46197⟩, True.intro⟩, step46198⟩, True.intro⟩, True.intro⟩, step46199⟩, step46200⟩, step46201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24897 : Forces 14 118 11 [1,8,0,10,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 9997 [(357,p 0x6db6cc4a0524e4c9314418834518828c2),(714,p 0x6db64a4a04a4e44831439882c518828c2),(358,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step24898 : Forces 14 118 11 [1,8,0,0,4,10,6,7,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24899 : Forces 14 118 11 [1,8,0,0,4,0,6,7,10,0,0,2,3] [] Required := by
  refine priced 9999 [(317,p 0x6db354916a40a51c992628f2c518828c2),(318,p 0x6db354914a40a51c990628f2c518828c2),(317,p 0x6db314914a40a51c990628d2c518828c2),(318,p 0x6ca52878c628b1c318818c2),(159,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step24900 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,10,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x6cd5a8d94940a49c990628f2c518828c2),(227,p 0x6cd5a8c94940a49c890628d2c518828c2),(227,p 0x6cd5a8a94940a49c890628d2c418820c2),(455,p 0x6cd5a8a94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step46202 : Forces 14 118 12 [1,8,0,0,4,0,6,7,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46203 : Forces 14 118 12 [1,8,11,0,4,0,6,7,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d525281293911cc5162906),(1428,p 0xaa64a503463142908),(1429,p 0x5494a42108)] ?_
  decide +kernel

theorem step46204 : Forces 14 118 12 [1,8,0,11,4,0,6,7,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step46205 : Forces 14 118 12 [1,8,0,0,4,11,6,7,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46206 : Forces 14 118 12 [1,8,0,0,4,0,6,7,11,0,10,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354916a40a51c992628f2c518828c2),(454,p 0x1b354914a40a51c990628f2c518828c2),(455,p 0xa52878c628b1c318818c2),(454,p 0x18c6)] ?_
  decide +kernel

theorem step46207 : Forces 14 118 12 [1,8,0,0,4,0,6,7,0,11,10,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24901 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46203⟩, step46204⟩, True.intro⟩, step46205⟩, True.intro⟩, True.intro⟩, step46206⟩, step46207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13215 : Forces 14 118 10 [1,8,0,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24896⟩, step24897⟩, True.intro⟩, step24898⟩, True.intro⟩, True.intro⟩, step24899⟩, step24900⟩, step24901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6262 : Forces 14 118 9 [1,8,0,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13215
  decide +kernel

theorem step13216 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step46208 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46209 : Forces 14 118 12 [1,9,8,11,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46210 : Forces 14 118 12 [1,9,8,0,4,11,6,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step46211 : Forces 14 118 12 [1,9,8,0,4,0,6,7,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step46212 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,11,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e4c831468a41852082902),(357,p 0x366ad454a4a04a4e44831458a41842082102),(358,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step46213 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24902 : Forces 14 118 11 [1,9,8,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46209⟩, True.intro⟩, step46210⟩, True.intro⟩, True.intro⟩, step46211⟩, step46212⟩, step46213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13217 : Forces 14 118 10 [1,9,8,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step24902
  decide +kernel

theorem step13218 : Forces 14 118 10 [1,0,8,9,4,0,6,7,0,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step13219 : Forces 14 118 10 [1,0,8,0,4,9,6,7,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step13220 : Forces 14 118 10 [1,0,8,0,4,0,6,7,9,0,0,2,3] [] Required := by
  refine priced 10000 [(45,p 0x6db354918a40a51c99262911c831a3082),(717,p 0x6db354918a40a51c992628f1883162882),(45,p 0x6db354914a40a51c992628f1883162882),(135,p 0x6ca52878c628b10830e1882),(134,p 0x6ca52868c628b10830e1882),(135,p 0x1b294a1a318a10840e1882)] ?_
  decide +kernel

theorem step13221 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,9,0,2,3] [] Required := by
  refine priced 9999 [(660,p 0x6cd5a8d96940a49c990628f1883162882),(95,p 0x6cd5a8a94940a49c890628d1483162882),(377,p 0x6cd5a8a94940949c890628b14830e1882),(94,p 0x366ad45494a088e628b14830e1882)] ?_
  decide +kernel

theorem step13222 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,0,9,2,3] [] Required := by
  refine priced 10002 [(185,p 0x36d98940a49c990628f1883162882),(278,p 0x36d96940a49c990628f1883162882),(93,p 0x36c94940949c890628d1483162882),(648,p 0x36a92940949c88e628b14830e1882),(740,p 0x55325281a318a14840e1882)] ?_
  decide +kernel

theorem step6263 : Forces 14 118 9 [1,0,8,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13217⟩, True.intro⟩, step13218⟩, True.intro⟩, step13219⟩, True.intro⟩, True.intro⟩, step13220⟩, step13221⟩, step13222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6264 : Forces 14 118 9 [1,0,0,8,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0xdb6d96940a49c99062873106962882),(139,p 0xdb6a92940949c89062873105962882),(139,p 0x36aa64a503c631438e1882)] ?_
  decide +kernel

theorem step6265 : Forces 14 118 9 [1,0,0,0,4,8,6,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6266 : Forces 14 118 9 [1,0,0,0,4,0,6,7,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a39320c51e6962882),(217,p 0xd94a50f18c51238e1882)] ?_
  decide +kernel

theorem step6267 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,8,0,2,3] [] Required := by
  refine priced 10001 [(208,p 0xd9ab51b35281a939528c52279a3082),(296,p 0xd9ab51b2d2814939120c51a5962882),(564,p 0xd9ab515292812939120c51a5922082),(89,p 0x6cd5a8a9294111cc51648e1882),(327,p 0x38a1082)] ?_
  decide +kernel

theorem step6268 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,0,8,2,3] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step2661 : Forces 14 118 8 [1,0,0,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6262⟩, step6263⟩, step6264⟩, True.intro⟩, step6265⟩, True.intro⟩, True.intro⟩, step6266⟩, step6267⟩, step6268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2662 : Forces 14 118 8 [1,0,0,0,4,0,6,0,7,0,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x1b6cd524a94839324c51e6962882),(294,p 0x1b6cd524a94839320c51a5962882),(294,p 0x1b64a524992838f1cc51648e1882),(295,p 0x18b58842038a1082)] ?_
  decide +kernel

theorem step2663 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(496,p 0x1b356a36b94839320c51e6962882),(213,p 0x1b356a36a94839320c51e6962882),(71,p 0x1b356a32a94839120c51a5962882),(284,p 0x1b356a2aa92839120c51658e1882),(142,p 0x1b356a2a99083911cc51648e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step2664 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,0,7,2,3] [] Required := by
  refine priced 10000 [(448,p 0xdb6b94839320c51e6962882),(276,p 0xdb6a92839120c51a5962882),(379,p 0xdaa992838f1cc51648e1882),(173,p 0xaa6990838f18c51638e1882),(517,p 0xaa6890838f18c51638a1082),(35,p 0x4d121071638a1082),(448,p 0x4c842038a1082)] ?_
  decide +kernel

theorem step2665 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
