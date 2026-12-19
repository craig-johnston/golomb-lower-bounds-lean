import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2564 : Forces 14 118 8 [1,0,4,0,6,0,0,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f1883162882),(2,p 0x36daaaa688e628d1083122082),(2,p 0xdaa9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2565 : Forces 14 118 8 [1,7,4,0,6,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(114,p 0x1b6db55344831468c41852082902),(113,p 0x1b6d755344831468c41852082902),(114,p 0x1b6d755344731468c41852082902),(568,p 0x1b6d755344731458a41852082902),(909,p 0x6d555344f18c5122106),(227,p 0x1b55344f3463142108),(1364,p 0xaa689e318c)] ?_
  decide +kernel

theorem step2566 : Forces 14 118 8 [1,0,4,7,6,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398818c3162882),(2,p 0xdb6aaa9a2398a18c4122082),(2,p 0x6d54d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2567 : Forces 14 118 8 [1,0,4,0,6,7,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(269,p 0x1b6db6d528e61272911c831a3082),(337,p 0x1b6db65524e612728f1c831a3082),(17,p 0x1b6d955320e610728d1883162882),(17,p 0x1b6d54d120e610728b14830e1882),(252,p 0x1b6d54d120e60e728b14830e1882),(657,p 0x6554d11ce70e1882),(50,p 0x14a5111ce70a1082)] ?_
  decide +kernel

theorem step6149 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24414 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24415 : Forces 14 118 11 [1,8,4,10,6,0,7,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step24416 : Forces 14 118 11 [1,8,4,0,6,10,7,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d55532107162106)] ?_
  decide +kernel

theorem step45206 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step45207 : Forces 14 118 12 [1,8,4,11,6,0,7,10,0,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step45208 : Forces 14 118 12 [1,8,4,0,6,11,7,10,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step159822 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,0,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step159823 : Forces 14 118 15 [1,8,4,14,6,0,7,10,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step159824 : Forces 14 118 15 [1,8,4,0,6,14,7,10,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173324 : Forces 14 118 16 [1,8,4,0,6,0,7,10,11,14,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173325 : Forces 14 118 16 [1,8,4,15,6,0,7,10,11,14,0,2,3] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step173326 : Forces 14 118 16 [1,8,4,0,6,15,7,10,11,14,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step173327 : Forces 14 118 16 [1,8,4,0,6,0,7,10,11,14,15,2,3] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step159825 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,14,0,2,3] [] Required := by
  refine splitGap ?_ step173324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173325⟩, True.intro⟩, step173326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159826 : Forces 14 118 15 [1,8,4,0,6,0,7,10,11,0,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step131301 : Forces 14 118 14 [1,8,4,0,6,0,7,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step159822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159823⟩, True.intro⟩, step159824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159825⟩, step159826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83782 : Forces 14 118 13 [1,8,4,0,6,0,7,10,11,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131301
  decide +kernel

theorem step45209 : Forces 14 118 12 [1,8,4,0,6,0,7,10,11,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83782
  decide +kernel

theorem step45210 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step45211 : Forces 14 118 12 [1,8,4,0,6,0,7,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24417 : Forces 14 118 11 [1,8,4,0,6,0,7,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45207⟩, True.intro⟩, step45208⟩, True.intro⟩, True.intro⟩, step45209⟩, step45210⟩, step45211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45212 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45213 : Forces 14 118 12 [1,8,4,11,6,0,7,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step45214 : Forces 14 118 12 [1,8,4,0,6,11,7,0,10,0,0,2,3] [] Required := by
  refine priced 9999 [(645,p 0x36d9aa495290712830941478e41862083102),(323,p 0xdaa52924c841c2908),(322,p 0x36a94a4884202108),(2258,p 0x5ca5284210)] ?_
  decide +kernel

theorem step159827 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,0,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step159828 : Forces 14 118 15 [1,8,4,14,6,0,7,11,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step159829 : Forces 14 118 15 [1,8,4,0,6,14,7,11,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173328 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,14,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173329 : Forces 14 118 16 [1,8,4,15,6,0,7,11,10,14,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step173330 : Forces 14 118 16 [1,8,4,0,6,15,7,11,10,14,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step180461 : Forces 14 118 17 [1,8,4,0,6,0,7,11,10,14,15,2,3] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step180462 : Forces 14 118 17 [1,8,4,16,6,0,7,11,10,14,15,2,3] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step180463 : Forces 14 118 17 [1,8,4,0,6,16,7,11,10,14,15,2,3] [] Required := by
  refine collision 5 8 9 13 34 ?_
  decide +kernel

theorem step173331 : Forces 14 118 16 [1,8,4,0,6,0,7,11,10,14,15,2,3] [] Required := by
  refine splitGap ?_ step180461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180462⟩, True.intro⟩, step180463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159830 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,14,0,2,3] [] Required := by
  refine splitGap ?_ step173328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173329⟩, True.intro⟩, step173330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159831 : Forces 14 118 15 [1,8,4,0,6,0,7,11,10,0,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step131302 : Forces 14 118 14 [1,8,4,0,6,0,7,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step159827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159828⟩, True.intro⟩, step159829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159830⟩, step159831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83783 : Forces 14 118 13 [1,8,4,0,6,0,7,11,10,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131302
  decide +kernel

theorem step45215 : Forces 14 118 12 [1,8,4,0,6,0,7,11,10,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83783
  decide +kernel

theorem step45216 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step45217 : Forces 14 118 12 [1,8,4,0,6,0,7,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24418 : Forces 14 118 11 [1,8,4,0,6,0,7,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45213⟩, True.intro⟩, step45214⟩, True.intro⟩, step45215⟩, True.intro⟩, step45216⟩, step45217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24419 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daa520e4c831468c41852082902),(1,p 0x6cd5a8aa64a0e44731458a41842082102),(1,p 0x5ad64c8420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step24420 : Forces 14 118 11 [1,8,4,0,6,0,7,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step13028 : Forces 14 118 10 [1,8,4,0,6,0,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24415⟩, True.intro⟩, step24416⟩, True.intro⟩, step24417⟩, step24418⟩, step24419⟩, step24420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6150 : Forces 14 118 9 [1,8,4,0,6,0,7,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13028
  decide +kernel

theorem step6151 : Forces 14 118 9 [1,0,4,8,6,0,7,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6152 : Forces 14 118 9 [1,0,4,0,6,8,7,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step6153 : Forces 14 118 9 [1,0,4,0,6,0,7,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0xdb6d94940a49c990628d1883162882),(384,p 0xdb6c94940a49c990628d1483162882),(385,p 0xdb6a94940949c890628b1483122082),(384,p 0x1b55325281e318a10840e1882)] ?_
  decide +kernel

theorem step6154 : Forces 14 118 9 [1,0,4,0,6,0,7,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0xdb66a9254a41c990628d1883162882),(477,p 0xd94a51321071e318a10840e1882)] ?_
  decide +kernel

theorem step6155 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6156 : Forces 14 118 9 [1,0,4,0,6,0,7,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(652,p 0x6db5ca41c990628f1883162882),(218,p 0x6d54c941c78e628b1483122082),(217,p 0x6d54c841c78c628b10830e1882),(109,p 0x5534c841c78c628b10830e1882),(543,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step2568 : Forces 14 118 8 [1,0,4,0,6,0,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6150⟩, True.intro⟩, step6151⟩, True.intro⟩, step6152⟩, True.intro⟩, step6153⟩, step6154⟩, step6155⟩, step6156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6157 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24421 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24422 : Forces 14 118 11 [1,8,4,10,6,0,0,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step24423 : Forces 14 118 11 [1,8,4,0,6,10,0,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(351,p 0x6db6cd4a0a92730939478c41862083102),(526,p 0x6db54a4a0990730839468c41852082902),(176,p 0xdaa992940839c2108),(2105,p 0x175494a439ce)] ?_
  decide +kernel

theorem step24424 : Forces 14 118 11 [1,8,4,0,6,0,10,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x6db64a4a0524e4c831468c41852082902),(588,p 0x6db54a4a04a4e44731458a41842082102),(589,p 0x36aa64a503463142108),(588,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24425 : Forces 14 118 11 [1,8,4,0,6,0,0,7,10,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db314914a4154c831468c41852082902),(1429,p 0xdaa529244d18c5122106),(714,p 0x294a1e318c)] ?_
  decide +kernel

theorem step24426 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8c94941544831468c41852082902),(2,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step24427 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step13029 : Forces 14 118 10 [1,8,4,0,6,0,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24422⟩, True.intro⟩, step24423⟩, step24424⟩, True.intro⟩, step24425⟩, step24426⟩, step24427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6158 : Forces 14 118 9 [1,8,4,0,6,0,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13029
  decide +kernel

theorem step6159 : Forces 14 118 9 [1,0,4,8,6,0,0,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6160 : Forces 14 118 9 [1,0,4,0,6,8,0,7,0,0,0,2,3] [] Required := by
  refine priced 10004 [(147,p 0xdb6d9a941528e61272911c831a3082),(324,p 0xdb6d9a941524e612728f18831a3082),(470,p 0xdb6a94941320e610728d1483122082),(59,p 0xdb6a94941320e610728b14830e1882),(59,p 0x1b55325282239cc10840e1882),(500,p 0xcaa4a521ce70e1882)] ?_
  decide +kernel

theorem step6161 : Forces 14 118 9 [1,0,4,0,6,0,8,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0xdb6d94940a49c990628d1883162882),(384,p 0xdb6c94940a49c990628d1483162882),(385,p 0xdb6a94940949c890628b1483122082),(384,p 0x1b55325281e318a10840e1882)] ?_
  decide +kernel

theorem step6162 : Forces 14 118 9 [1,0,4,0,6,0,0,7,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6163 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a990628d1883162882),(1,p 0xd9ab515292826890628b1483122082),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6164 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,0,8,2,3] [] Required := by
  refine priced 10000 [(669,p 0x6db2d282a990628f1883162882),(70,p 0x6d525282688e628d1483162882),(317,p 0x6d525282278c628b10830e1882),(176,p 0x55325282278c628b10830e1882),(353,p 0x154c94a089e318a10840e1882),(176,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step2569 : Forces 14 118 8 [1,0,4,0,6,0,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6158⟩, True.intro⟩, step6159⟩, True.intro⟩, step6160⟩, step6161⟩, True.intro⟩, step6162⟩, step6163⟩, step6164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2570 : Forces 14 118 8 [1,0,4,0,6,0,0,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6cd524aaa990628d1883162882),(834,p 0x1b54a5249a278c628910830e1882)] ?_
  decide +kernel

theorem step2571 : Forces 14 118 8 [1,0,4,0,6,0,0,0,0,7,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b356a36aaa990628d1883162882),(417,p 0x1b356a2aaa288e628b14830e1882),(417,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step2572 : Forces 14 118 8 [1,0,4,0,6,0,0,0,0,0,7,2,3] [] Required := by
  refine priced 10000 [(642,p 0xdb6baa990628f1883162882),(67,p 0xdb6aa688e628d1883122082),(68,p 0xdaa9a688e628b1483122082),(101,p 0xdaa9a278c628b10830e1882),(642,p 0xba69a278c628910830e1882),(203,p 0xaa69a268c628910830e1882),(135,p 0x12948f18c60a1082)] ?_
  decide +kernel

theorem step1373 : Forces 14 118 7 [1,0,4,0,6,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2565⟩, True.intro⟩, step2566⟩, True.intro⟩, step2567⟩, step2568⟩, step2569⟩, step2570⟩, step2571⟩, step2572⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
