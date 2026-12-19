import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10564 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37128 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step37129 : Forces 14 118 11 [1,8,4,10,6,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step37130 : Forces 14 118 11 [1,8,4,0,6,10,7,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(444,p 0x6db6d5290712830941478e41862083102),(223,p 0x6db555250710830841468c41852082902),(1555,p 0x6d54c84202108),(2445,p 0xaa64210)] ?_
  decide +kernel

theorem step70020 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70021 : Forces 14 118 12 [1,8,4,11,6,0,7,10,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step70022 : Forces 14 118 12 [1,8,4,0,6,11,7,10,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step169149 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169150 : Forces 14 118 15 [1,8,4,14,6,0,7,10,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step169151 : Forces 14 118 15 [1,8,4,0,6,14,7,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178168 : Forces 14 118 16 [1,8,4,0,6,0,7,10,11,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178169 : Forces 14 118 16 [1,8,4,15,6,0,7,10,11,14,0,3,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step178170 : Forces 14 118 16 [1,8,4,0,6,15,7,10,11,14,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step183614 : Forces 14 118 17 [1,8,4,0,6,0,7,10,11,14,15,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183615 : Forces 14 118 17 [1,8,4,16,6,0,7,10,11,14,15,3,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step183616 : Forces 14 118 17 [1,8,4,0,6,16,7,10,11,14,15,3,2] [] Required := by
  refine collision 4 7 9 11 29 ?_
  decide +kernel

theorem step178171 : Forces 14 118 16 [1,8,4,0,6,0,7,10,11,14,15,3,2] [] Required := by
  refine splitGap ?_ step183614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183615⟩, True.intro⟩, step183616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169152 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,14,0,3,2] [] Required := by
  refine splitGap ?_ step178168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178169⟩, True.intro⟩, step178170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169153 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,0,14,3,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step151897 : Forces 14 118 14 [1,8,4,0,6,0,7,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step169149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169150⟩, True.intro⟩, step169151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169152⟩, step169153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116490 : Forces 14 118 13 [1,8,4,0,6,0,7,10,11,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151897
  decide +kernel

theorem step70023 : Forces 14 118 12 [1,8,4,0,6,0,7,10,11,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116490
  decide +kernel

theorem step70024 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70025 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step37131 : Forces 14 118 11 [1,8,4,0,6,0,7,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70021⟩, True.intro⟩, step70022⟩, True.intro⟩, True.intro⟩, step70023⟩, step70024⟩, step70025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70026 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70027 : Forces 14 118 12 [1,8,4,11,6,0,7,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70028 : Forces 14 118 12 [1,8,4,0,6,11,7,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x36a94a4932107162106),(3334,p 0x5294)] ?_
  decide +kernel

theorem step169154 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169155 : Forces 14 118 15 [1,8,4,14,6,0,7,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169156 : Forces 14 118 15 [1,8,4,0,6,14,7,11,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178172 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178173 : Forces 14 118 16 [1,8,4,15,6,0,7,11,10,14,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step178174 : Forces 14 118 16 [1,8,4,0,6,15,7,11,10,14,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178175 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,14,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step169157 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178173⟩, True.intro⟩, step178174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178176 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,0,14,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step178177 : Forces 14 118 16 [1,8,4,15,6,0,7,11,10,0,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step178178 : Forces 14 118 16 [1,8,4,0,6,15,7,11,10,0,14,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step183617 : Forces 14 118 17 [1,8,4,0,6,0,7,11,10,15,14,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183618 : Forces 14 118 17 [1,8,4,16,6,0,7,11,10,15,14,3,2] [] Required := by
  refine collision 1 5 9 13 34 ?_
  decide +kernel

theorem step183619 : Forces 14 118 17 [1,8,4,0,6,16,7,11,10,15,14,3,2] [] Required := by
  refine collision 5 8 9 13 34 ?_
  decide +kernel

theorem step178179 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,15,14,3,2] [] Required := by
  refine splitGap ?_ step183617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183618⟩, True.intro⟩, step183619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169158 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,0,14,3,2] [] Required := by
  refine splitGap ?_ step178176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178177⟩, True.intro⟩, step178178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151898 : Forces 14 118 14 [1,8,4,0,6,0,7,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169155⟩, True.intro⟩, step169156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169157⟩, step169158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116491 : Forces 14 118 13 [1,8,4,0,6,0,7,11,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151898
  decide +kernel

theorem step70029 : Forces 14 118 12 [1,8,4,0,6,0,7,11,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116491
  decide +kernel

theorem step169159 : Forces 14 118 15 [1,8,4,0,6,0,7,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step169160 : Forces 14 118 15 [1,8,4,14,6,0,7,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step169161 : Forces 14 118 15 [1,8,4,0,6,14,7,0,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step169162 : Forces 14 118 15 [1,8,4,0,6,0,7,14,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step169163 : Forces 14 118 15 [1,8,4,0,6,0,7,0,10,11,14,3,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step151899 : Forces 14 118 14 [1,8,4,0,6,0,7,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step169159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169160⟩, True.intro⟩, step169161⟩, True.intro⟩, step169162⟩, True.intro⟩, True.intro⟩, step169163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116492 : Forces 14 118 13 [1,8,4,0,6,0,7,0,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151899
  decide +kernel

theorem step70030 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116492
  decide +kernel

theorem step70031 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step37132 : Forces 14 118 11 [1,8,4,0,6,0,7,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70027⟩, True.intro⟩, step70028⟩, True.intro⟩, step70029⟩, True.intro⟩, step70030⟩, step70031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70032 : Forces 14 118 12 [1,8,4,0,6,0,7,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70033 : Forces 14 118 12 [1,8,4,11,6,0,7,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step70034 : Forces 14 118 12 [1,8,4,0,6,11,7,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0x366ad46d5290712830841478c41852082902),(435,p 0x1b356a2a990838841858a41842082102),(869,p 0x365ad45532107162106),(1739,p 0x264210)] ?_
  decide +kernel

theorem step70035 : Forces 14 118 12 [1,8,4,0,6,0,7,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70036 : Forces 14 118 12 [1,8,4,0,6,0,7,0,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e44831468c41852082902),(1,p 0x16b588420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step70037 : Forces 14 118 12 [1,8,4,0,6,0,7,0,0,10,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e1cc6122106)] ?_
  decide +kernel

theorem step37133 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70033⟩, True.intro⟩, step70034⟩, True.intro⟩, step70035⟩, step70036⟩, True.intro⟩, step70037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37134 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step19863 : Forces 14 118 10 [1,8,4,0,6,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37129⟩, True.intro⟩, step37130⟩, True.intro⟩, step37131⟩, step37132⟩, step37133⟩, step37134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10565 : Forces 14 118 9 [1,8,4,0,6,0,7,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step19863
  decide +kernel

theorem step10566 : Forces 14 118 9 [1,0,4,8,6,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10567 : Forces 14 118 9 [1,0,4,0,6,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step19864 : Forces 14 118 10 [1,0,4,0,6,0,7,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70038 : Forces 14 118 12 [1,9,4,0,6,0,7,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70039 : Forces 14 118 12 [1,9,4,11,6,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step70040 : Forces 14 118 12 [1,9,4,0,6,11,7,8,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step116493 : Forces 14 118 13 [1,9,4,0,6,0,7,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step116494 : Forces 14 118 13 [1,9,4,12,6,0,7,8,11,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step116495 : Forces 14 118 13 [1,9,4,0,6,12,7,8,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step183620 : Forces 14 118 17 [1,9,4,0,6,0,7,8,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183621 : Forces 14 118 17 [1,9,4,16,6,0,7,8,11,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step183622 : Forces 14 118 17 [1,9,4,0,6,16,7,8,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step183623 : Forces 14 118 17 [1,9,4,0,6,0,7,8,11,12,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step178180 : Forces 14 118 16 [1,9,4,0,6,0,7,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step183620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183621⟩, True.intro⟩, step183622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169164 : Forces 14 118 15 [1,9,4,0,6,0,7,8,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step178180
  decide +kernel

theorem step151900 : Forces 14 118 14 [1,9,4,0,6,0,7,8,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169164
  decide +kernel

theorem step116496 : Forces 14 118 13 [1,9,4,0,6,0,7,8,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151900
  decide +kernel

theorem step116497 : Forces 14 118 13 [1,9,4,0,6,0,7,8,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step70041 : Forces 14 118 12 [1,9,4,0,6,0,7,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116494⟩, True.intro⟩, step116495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116496⟩, step116497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116498 : Forces 14 118 13 [1,9,4,0,6,0,7,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116499 : Forces 14 118 13 [1,9,4,12,6,0,7,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step116500 : Forces 14 118 13 [1,9,4,0,6,12,7,8,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step183624 : Forces 14 118 17 [1,9,4,0,6,0,7,8,12,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183625 : Forces 14 118 17 [1,9,4,16,6,0,7,8,12,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183626 : Forces 14 118 17 [1,9,4,0,6,16,7,8,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step183627 : Forces 14 118 17 [1,9,4,0,6,0,7,8,12,11,16,3,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step178181 : Forces 14 118 16 [1,9,4,0,6,0,7,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step183624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183625⟩, True.intro⟩, step183626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169165 : Forces 14 118 15 [1,9,4,0,6,0,7,8,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step178181
  decide +kernel

theorem step151901 : Forces 14 118 14 [1,9,4,0,6,0,7,8,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169165
  decide +kernel

theorem step116501 : Forces 14 118 13 [1,9,4,0,6,0,7,8,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151901
  decide +kernel

theorem step116502 : Forces 14 118 13 [1,9,4,0,6,0,7,8,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step70042 : Forces 14 118 12 [1,9,4,0,6,0,7,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116499⟩, True.intro⟩, step116500⟩, True.intro⟩, True.intro⟩, step116501⟩, True.intro⟩, step116502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70043 : Forces 14 118 12 [1,9,4,0,6,0,7,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37135 : Forces 14 118 11 [1,9,4,0,6,0,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70039⟩, True.intro⟩, step70040⟩, True.intro⟩, True.intro⟩, step70041⟩, step70042⟩, step70043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19865 : Forces 14 118 10 [1,9,4,0,6,0,7,8,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37135
  decide +kernel

theorem step19866 : Forces 14 118 10 [1,0,4,9,6,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step19867 : Forces 14 118 10 [1,0,4,0,6,9,7,8,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step19868 : Forces 14 118 10 [1,0,4,0,6,0,7,8,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step19869 : Forces 14 118 10 [1,0,4,0,6,0,7,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step19870 : Forces 14 118 10 [1,0,4,0,6,0,7,8,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940949c88e628b14830e1882),(1,p 0x2ea92940949c78c628b14830e1882)] ?_
  decide +kernel

theorem step10568 : Forces 14 118 9 [1,0,4,0,6,0,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19865⟩, True.intro⟩, step19866⟩, True.intro⟩, step19867⟩, True.intro⟩, True.intro⟩, step19868⟩, step19869⟩, step19870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19871 : Forces 14 118 10 [1,0,4,0,6,0,7,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70044 : Forces 14 118 12 [1,9,4,0,6,0,7,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70045 : Forces 14 118 12 [1,9,4,11,6,0,7,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70046 : Forces 14 118 12 [1,9,4,0,6,11,7,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(417,p 0xdaa52924c841c2108),(417,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step116503 : Forces 14 118 13 [1,9,4,0,6,0,7,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step116504 : Forces 14 118 13 [1,9,4,12,6,0,7,11,8,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step116505 : Forces 14 118 13 [1,9,4,0,6,12,7,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step116506 : Forces 14 118 13 [1,9,4,0,6,0,7,11,8,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116507 : Forces 14 118 13 [1,9,4,0,6,0,7,11,8,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x529418c6122106),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step70047 : Forces 14 118 12 [1,9,4,0,6,0,7,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step116503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116504⟩, True.intro⟩, step116505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116506⟩, step116507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116508 : Forces 14 118 13 [1,9,4,0,6,0,7,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116509 : Forces 14 118 13 [1,9,4,12,6,0,7,0,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step116510 : Forces 14 118 13 [1,9,4,0,6,12,7,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116511 : Forces 14 118 13 [1,9,4,0,6,0,7,12,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116512 : Forces 14 118 13 [1,9,4,0,6,0,7,0,8,11,12,3,2] [] Required := by
  refine priced 5000 [(769,p 0x264a0e44731458a41842082102),(385,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70048 : Forces 14 118 12 [1,9,4,0,6,0,7,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step116508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116509⟩, True.intro⟩, step116510⟩, True.intro⟩, step116511⟩, True.intro⟩, True.intro⟩, step116512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70049 : Forces 14 118 12 [1,9,4,0,6,0,7,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37136 : Forces 14 118 11 [1,9,4,0,6,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70045⟩, True.intro⟩, step70046⟩, True.intro⟩, step70047⟩, True.intro⟩, step70048⟩, step70049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19872 : Forces 14 118 10 [1,9,4,0,6,0,7,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37136
  decide +kernel

theorem step19873 : Forces 14 118 10 [1,0,4,9,6,0,7,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19874 : Forces 14 118 10 [1,0,4,0,6,9,7,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step19875 : Forces 14 118 10 [1,0,4,0,6,0,7,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step19876 : Forces 14 118 10 [1,0,4,0,6,0,7,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step19877 : Forces 14 118 10 [1,0,4,0,6,0,7,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10569 : Forces 14 118 9 [1,0,4,0,6,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step19871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19872⟩, True.intro⟩, step19873⟩, True.intro⟩, step19874⟩, True.intro⟩, step19875⟩, True.intro⟩, step19876⟩, step19877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19878 : Forces 14 118 10 [1,0,4,0,6,0,7,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70050 : Forces 14 118 12 [1,9,4,0,6,0,7,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70051 : Forces 14 118 12 [1,9,4,11,6,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116513 : Forces 14 118 13 [1,9,4,0,6,11,7,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116514 : Forces 14 118 13 [1,9,4,12,6,11,7,0,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step178182 : Forces 14 118 16 [1,9,4,0,6,11,7,12,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178183 : Forces 14 118 16 [1,9,4,15,6,11,7,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step183628 : Forces 14 118 17 [1,9,4,0,6,11,7,12,15,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183629 : Forces 14 118 17 [1,9,4,16,6,11,7,12,15,8,0,3,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step183630 : Forces 14 118 17 [1,9,4,0,6,11,7,12,15,8,16,3,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step178184 : Forces 14 118 16 [1,9,4,0,6,11,7,12,15,8,0,3,2] [] Required := by
  refine splitGap ?_ step183628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178185 : Forces 14 118 16 [1,9,4,0,6,11,7,12,0,8,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step169166 : Forces 14 118 15 [1,9,4,0,6,11,7,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step178182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178184⟩, True.intro⟩, step178185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151902 : Forces 14 118 14 [1,9,4,0,6,11,7,12,0,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169166
  decide +kernel

theorem step116515 : Forces 14 118 13 [1,9,4,0,6,11,7,12,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151902
  decide +kernel

theorem step116516 : Forces 14 118 13 [1,9,4,0,6,11,7,0,12,8,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1b356a1ab495290712830841478c41852082902),(513,p 0xd9ab5132107162106),(1539,p 0x4210)] ?_
  decide +kernel

theorem step116517 : Forces 14 118 13 [1,9,4,0,6,11,7,0,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70052 : Forces 14 118 12 [1,9,4,0,6,11,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116515⟩, step116516⟩, True.intro⟩, step116517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116518 : Forces 14 118 13 [1,9,4,0,6,0,7,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116519 : Forces 14 118 13 [1,9,4,12,6,0,7,11,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step116520 : Forces 14 118 13 [1,9,4,0,6,12,7,11,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step116521 : Forces 14 118 13 [1,9,4,0,6,0,7,11,12,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116522 : Forces 14 118 13 [1,9,4,0,6,0,7,11,0,8,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step70053 : Forces 14 118 12 [1,9,4,0,6,0,7,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116519⟩, True.intro⟩, step116520⟩, True.intro⟩, True.intro⟩, step116521⟩, True.intro⟩, step116522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116523 : Forces 14 118 13 [1,9,4,0,6,0,7,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116524 : Forces 14 118 13 [1,9,4,12,6,0,7,0,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step116525 : Forces 14 118 13 [1,9,4,0,6,12,7,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116526 : Forces 14 118 13 [1,9,4,0,6,0,7,12,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116527 : Forces 14 118 13 [1,9,4,0,6,0,7,0,11,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70054 : Forces 14 118 12 [1,9,4,0,6,0,7,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step116523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116524⟩, True.intro⟩, step116525⟩, True.intro⟩, step116526⟩, True.intro⟩, True.intro⟩, step116527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70055 : Forces 14 118 12 [1,9,4,0,6,0,7,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37137 : Forces 14 118 11 [1,9,4,0,6,0,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70051⟩, True.intro⟩, step70052⟩, True.intro⟩, step70053⟩, step70054⟩, True.intro⟩, step70055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19879 : Forces 14 118 10 [1,9,4,0,6,0,7,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37137
  decide +kernel

theorem step19880 : Forces 14 118 10 [1,0,4,9,6,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19881 : Forces 14 118 10 [1,0,4,0,6,9,7,0,0,8,0,3,2] [] Required := by
  refine priced 100 [(3,p 0x6cd5a8daa520e250612828f1883162882),(5,p 0x6cd5a8daa520e250610828f1883162882),(4,p 0x366ad4553210710830b10830e1882),(4,p 0x5ad64d121070e1882),(1,p 0x1321080e1882)] ?_
  decide +kernel

theorem step19882 : Forces 14 118 10 [1,0,4,0,6,0,7,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step19883 : Forces 14 118 10 [1,0,4,0,6,0,7,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step19884 : Forces 14 118 10 [1,0,4,0,6,0,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step10570 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step19878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19879⟩, True.intro⟩, step19880⟩, True.intro⟩, step19881⟩, True.intro⟩, step19882⟩, step19883⟩, True.intro⟩, step19884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10571 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4549 : Forces 14 118 8 [1,0,4,0,6,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10565⟩, True.intro⟩, step10566⟩, True.intro⟩, step10567⟩, True.intro⟩, step10568⟩, step10569⟩, step10570⟩, step10571⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
