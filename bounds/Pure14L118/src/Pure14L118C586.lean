import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18117 : Forces 14 118 10 [1,7,0,0,3,0,5,0,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34084 : Forces 14 118 11 [1,7,9,0,3,0,5,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step34085 : Forces 14 118 11 [1,7,9,10,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step34086 : Forces 14 118 11 [1,7,9,0,3,10,5,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(588,p 0x6db6d5290712830941478e41862083102),(294,p 0x1b5d54c841c2908),(883,p 0x1b5534c841c2108),(294,p 0x1b55344841c2108)] ?_
  decide +kernel

theorem step65103 : Forces 14 118 12 [1,7,9,0,3,0,5,10,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65104 : Forces 14 118 12 [1,7,9,11,3,0,5,10,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65105 : Forces 14 118 12 [1,7,9,0,3,11,5,10,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step112060 : Forces 14 118 13 [1,7,9,0,3,0,5,10,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112061 : Forces 14 118 13 [1,7,9,12,3,0,5,10,11,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step112062 : Forces 14 118 13 [1,7,9,0,3,12,5,10,11,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step149976 : Forces 14 118 14 [1,7,9,0,3,0,5,10,11,12,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149977 : Forces 14 118 14 [1,7,9,13,3,0,5,10,11,12,0,4,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step149978 : Forces 14 118 14 [1,7,9,0,3,13,5,10,11,12,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step149979 : Forces 14 118 14 [1,7,9,0,3,0,5,10,11,12,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112063 : Forces 14 118 13 [1,7,9,0,3,0,5,10,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step149976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149977⟩, True.intro⟩, step149978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112064 : Forces 14 118 13 [1,7,9,0,3,0,5,10,11,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65106 : Forces 14 118 12 [1,7,9,0,3,0,5,10,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step112060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112061⟩, True.intro⟩, step112062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112063⟩, step112064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112065 : Forces 14 118 13 [1,7,9,0,3,0,5,10,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112066 : Forces 14 118 13 [1,7,9,12,3,0,5,10,0,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step112067 : Forces 14 118 13 [1,7,9,0,3,12,5,10,0,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step149980 : Forces 14 118 14 [1,7,9,0,3,0,5,10,12,11,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149981 : Forces 14 118 14 [1,7,9,13,3,0,5,10,12,11,0,4,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step149982 : Forces 14 118 14 [1,7,9,0,3,13,5,10,12,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step149983 : Forces 14 118 14 [1,7,9,0,3,0,5,10,12,11,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112068 : Forces 14 118 13 [1,7,9,0,3,0,5,10,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step149980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149981⟩, True.intro⟩, step149982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112069 : Forces 14 118 13 [1,7,9,0,3,0,5,10,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65107 : Forces 14 118 12 [1,7,9,0,3,0,5,10,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112066⟩, True.intro⟩, step112067⟩, True.intro⟩, True.intro⟩, step112068⟩, True.intro⟩, step112069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65108 : Forces 14 118 12 [1,7,9,0,3,0,5,10,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34087 : Forces 14 118 11 [1,7,9,0,3,0,5,10,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65104⟩, True.intro⟩, step65105⟩, True.intro⟩, True.intro⟩, step65106⟩, step65107⟩, step65108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65109 : Forces 14 118 12 [1,7,9,0,3,0,5,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step65110 : Forces 14 118 12 [1,7,9,11,3,0,5,0,10,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step65111 : Forces 14 118 12 [1,7,9,0,3,11,5,0,10,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step65112 : Forces 14 118 12 [1,7,9,0,3,0,5,11,10,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step112070 : Forces 14 118 13 [1,7,9,0,3,0,5,0,10,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step112071 : Forces 14 118 13 [1,7,9,12,3,0,5,0,10,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112072 : Forces 14 118 13 [1,7,9,0,3,12,5,0,10,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step112073 : Forces 14 118 13 [1,7,9,0,3,0,5,12,10,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112074 : Forces 14 118 13 [1,7,9,0,3,0,5,0,10,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65113 : Forces 14 118 12 [1,7,9,0,3,0,5,0,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step112070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112071⟩, True.intro⟩, step112072⟩, True.intro⟩, step112073⟩, True.intro⟩, True.intro⟩, step112074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65114 : Forces 14 118 12 [1,7,9,0,3,0,5,0,10,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34088 : Forces 14 118 11 [1,7,9,0,3,0,5,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step65109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65110⟩, True.intro⟩, step65111⟩, True.intro⟩, step65112⟩, True.intro⟩, step65113⟩, step65114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65115 : Forces 14 118 12 [1,7,9,0,3,0,5,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65116 : Forces 14 118 12 [1,7,9,11,3,0,5,0,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step65117 : Forces 14 118 12 [1,7,9,0,3,11,5,0,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step65118 : Forces 14 118 12 [1,7,9,0,3,0,5,11,0,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step112075 : Forces 14 118 13 [1,7,9,0,3,0,5,0,11,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step112076 : Forces 14 118 13 [1,7,9,12,3,0,5,0,11,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112077 : Forces 14 118 13 [1,7,9,0,3,12,5,0,11,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step112078 : Forces 14 118 13 [1,7,9,0,3,0,5,12,11,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112079 : Forces 14 118 13 [1,7,9,0,3,0,5,0,11,10,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65119 : Forces 14 118 12 [1,7,9,0,3,0,5,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step112075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112076⟩, True.intro⟩, step112077⟩, True.intro⟩, step112078⟩, True.intro⟩, True.intro⟩, step112079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65120 : Forces 14 118 12 [1,7,9,0,3,0,5,0,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34089 : Forces 14 118 11 [1,7,9,0,3,0,5,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65116⟩, True.intro⟩, step65117⟩, True.intro⟩, step65118⟩, step65119⟩, True.intro⟩, step65120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34090 : Forces 14 118 11 [1,7,9,0,3,0,5,0,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18118 : Forces 14 118 10 [1,7,9,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34085⟩, True.intro⟩, step34086⟩, True.intro⟩, step34087⟩, step34088⟩, step34089⟩, step34090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18119 : Forces 14 118 10 [1,7,0,9,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 49 [(1,p 0xdb6dae520e4c8314418834518828c2),(3,p 0xdb6dae520e4c8314398834518828c2),(1,p 0xdb6aa64a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step18120 : Forces 14 118 10 [1,7,0,0,3,9,5,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(52,p 0xdb6db65a0e29061482913c618830c2),(210,p 0xdb6dae520e25061282913c618830c2),(104,p 0xdb6daa520e25061282913c618830c2),(210,p 0xdb6daa520e250612828f34518828c2),(105,p 0xdb6aa6420e210610828d1c318818c2),(942,p 0x36baa990838b1c318818c2),(367,p 0x5294)] ?_
  decide +kernel

theorem step34091 : Forces 14 118 11 [1,7,0,0,3,0,5,9,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65121 : Forces 14 118 12 [1,7,10,0,3,0,5,9,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65122 : Forces 14 118 12 [1,7,10,11,3,0,5,9,0,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step65123 : Forces 14 118 12 [1,7,10,0,3,11,5,9,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step112080 : Forces 14 118 13 [1,7,10,0,3,0,5,9,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112081 : Forces 14 118 13 [1,7,10,12,3,0,5,9,11,0,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step112082 : Forces 14 118 13 [1,7,10,0,3,12,5,9,11,0,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step112083 : Forces 14 118 13 [1,7,10,0,3,0,5,9,11,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step112084 : Forces 14 118 13 [1,7,10,0,3,0,5,9,11,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65124 : Forces 14 118 12 [1,7,10,0,3,0,5,9,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step112080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112081⟩, True.intro⟩, step112082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112083⟩, step112084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112085 : Forces 14 118 13 [1,7,10,0,3,0,5,9,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112086 : Forces 14 118 13 [1,7,10,12,3,0,5,9,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112087 : Forces 14 118 13 [1,7,10,0,3,12,5,9,0,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step112088 : Forces 14 118 13 [1,7,10,0,3,0,5,9,12,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step112089 : Forces 14 118 13 [1,7,10,0,3,0,5,9,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65125 : Forces 14 118 12 [1,7,10,0,3,0,5,9,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112086⟩, True.intro⟩, step112087⟩, True.intro⟩, True.intro⟩, step112088⟩, True.intro⟩, step112089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65126 : Forces 14 118 12 [1,7,10,0,3,0,5,9,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34092 : Forces 14 118 11 [1,7,10,0,3,0,5,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65122⟩, True.intro⟩, step65123⟩, True.intro⟩, True.intro⟩, step65124⟩, step65125⟩, step65126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34093 : Forces 14 118 11 [1,7,0,10,3,0,5,9,0,0,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6db6cb4a0524e4c9314418834518828c2),(513,p 0x6db6cb4a0524e4c8314398834518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step34094 : Forces 14 118 11 [1,7,0,0,3,10,5,9,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step65127 : Forces 14 118 12 [1,7,0,0,3,0,5,9,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step65128 : Forces 14 118 12 [1,7,11,0,3,0,5,9,10,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step65129 : Forces 14 118 12 [1,7,0,11,3,0,5,9,10,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step65130 : Forces 14 118 12 [1,7,0,0,3,11,5,9,10,0,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step65131 : Forces 14 118 12 [1,7,0,0,3,0,5,9,10,11,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step112090 : Forces 14 118 13 [1,7,0,0,3,0,5,9,10,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step112091 : Forces 14 118 13 [1,7,12,0,3,0,5,9,10,0,11,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step112092 : Forces 14 118 13 [1,7,0,12,3,0,5,9,10,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step112093 : Forces 14 118 13 [1,7,0,0,3,12,5,9,10,0,11,4,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step112094 : Forces 14 118 13 [1,7,0,0,3,0,5,9,10,12,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step65132 : Forces 14 118 12 [1,7,0,0,3,0,5,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step112090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112091⟩, step112092⟩, True.intro⟩, step112093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34095 : Forces 14 118 11 [1,7,0,0,3,0,5,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step65127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65128⟩, step65129⟩, True.intro⟩, step65130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65131⟩, step65132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65133 : Forces 14 118 12 [1,7,0,0,3,0,5,9,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step112095 : Forces 14 118 13 [1,7,11,0,3,0,5,9,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112096 : Forces 14 118 13 [1,7,11,12,3,0,5,9,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112097 : Forces 14 118 13 [1,7,11,0,3,12,5,9,0,10,0,4,2] [] Required := by
  refine priced 10002 [(476,p 0x1b356a365250292712930949478c41852082902),(953,p 0x1b356a2a525025271a2906)] ?_
  decide +kernel

theorem step112098 : Forces 14 118 13 [1,7,11,0,3,0,5,9,12,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step112099 : Forces 14 118 13 [1,7,11,0,3,0,5,9,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65134 : Forces 14 118 12 [1,7,11,0,3,0,5,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112096⟩, True.intro⟩, step112097⟩, True.intro⟩, True.intro⟩, step112098⟩, True.intro⟩, step112099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65135 : Forces 14 118 12 [1,7,0,11,3,0,5,9,0,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step65136 : Forces 14 118 12 [1,7,0,0,3,11,5,9,0,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step65137 : Forces 14 118 12 [1,7,0,0,3,0,5,9,11,10,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step65138 : Forces 14 118 12 [1,7,0,0,3,0,5,9,0,10,11,4,2] [] Required := by
  refine priced 10000 [(625,p 0xd96940a49c890628f2c518828c2),(208,p 0xb94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step34096 : Forces 14 118 11 [1,7,0,0,3,0,5,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65134⟩, step65135⟩, True.intro⟩, step65136⟩, True.intro⟩, True.intro⟩, step65137⟩, True.intro⟩, step65138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34097 : Forces 14 118 11 [1,7,0,0,3,0,5,9,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step18121 : Forces 14 118 10 [1,7,0,0,3,0,5,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34092⟩, step34093⟩, True.intro⟩, step34094⟩, True.intro⟩, True.intro⟩, step34095⟩, step34096⟩, step34097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34098 : Forces 14 118 11 [1,7,0,0,3,0,5,0,9,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step65139 : Forces 14 118 12 [1,7,10,0,3,0,5,0,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step65140 : Forces 14 118 12 [1,7,10,11,3,0,5,0,9,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step65141 : Forces 14 118 12 [1,7,10,0,3,11,5,0,9,0,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830941478c41852082902),(1,p 0xdae52924c841c2908),(1,p 0x36529444841c2108)] ?_
  decide +kernel

theorem step112100 : Forces 14 118 13 [1,7,10,0,3,0,5,11,9,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112101 : Forces 14 118 13 [1,7,10,12,3,0,5,11,9,0,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step112102 : Forces 14 118 13 [1,7,10,0,3,12,5,11,9,0,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step112103 : Forces 14 118 13 [1,7,10,0,3,0,5,11,9,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c931478a41852082902)] ?_
  decide +kernel

theorem step112104 : Forces 14 118 13 [1,7,10,0,3,0,5,11,9,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65142 : Forces 14 118 12 [1,7,10,0,3,0,5,11,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step112100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112101⟩, True.intro⟩, step112102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112103⟩, step112104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65143 : Forces 14 118 12 [1,7,10,0,3,0,5,0,9,11,0,4,2] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692e520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step65144 : Forces 14 118 12 [1,7,10,0,3,0,5,0,9,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34099 : Forces 14 118 11 [1,7,10,0,3,0,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step65139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65140⟩, True.intro⟩, step65141⟩, True.intro⟩, step65142⟩, True.intro⟩, step65143⟩, step65144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34100 : Forces 14 118 11 [1,7,0,10,3,0,5,0,9,0,0,4,2] [] Required := by
  refine priced 80 [(1,p 0x6db35492e520e4c9314418834618830c2),(5,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db2d492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step34101 : Forces 14 118 11 [1,7,0,0,3,10,5,0,9,0,0,4,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35492e520e250612828f34618830c2),(244,p 0x6db35492e520e250612828f34518828c2),(244,p 0x6db35492a520e250612828f34518828c2),(366,p 0x1b64a524990838b1c318818c2),(365,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step34102 : Forces 14 118 11 [1,7,0,0,3,0,5,10,9,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6db354914a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step34103 : Forces 14 118 11 [1,7,0,0,3,0,5,0,9,10,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a86ad25ca41c992628f34518828c2),(1,p 0x6cd5a86ad254a41c890628d2c518828c2),(1,p 0x365ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step65145 : Forces 14 118 12 [1,7,0,0,3,0,5,0,9,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step112105 : Forces 14 118 13 [1,7,11,0,3,0,5,0,9,0,10,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step112106 : Forces 14 118 13 [1,7,11,12,3,0,5,0,9,0,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step112107 : Forces 14 118 13 [1,7,11,0,3,12,5,0,9,0,10,4,2] [] Required := by
  refine priced 10002 [(741,p 0xd9aa495290712830941478c41852082902),(370,p 0x2e52924c841c2908),(370,p 0x2e529244841c2908),(371,p 0x529444841c2108)] ?_
  decide +kernel

theorem step149984 : Forces 14 118 14 [1,7,11,0,3,0,5,12,9,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step149985 : Forces 14 118 14 [1,7,11,13,3,0,5,12,9,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149986 : Forces 14 118 14 [1,7,11,0,3,13,5,12,9,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step149987 : Forces 14 118 14 [1,7,11,0,3,0,5,12,9,13,10,4,2] [] Required := by
  refine priced 9 [(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step112108 : Forces 14 118 13 [1,7,11,0,3,0,5,12,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step149984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149985⟩, True.intro⟩, step149986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112109 : Forces 14 118 13 [1,7,11,0,3,0,5,0,9,12,10,4,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step65146 : Forces 14 118 12 [1,7,11,0,3,0,5,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step112105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112106⟩, True.intro⟩, step112107⟩, True.intro⟩, step112108⟩, True.intro⟩, step112109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65147 : Forces 14 118 12 [1,7,0,11,3,0,5,0,9,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step65148 : Forces 14 118 12 [1,7,0,0,3,11,5,0,9,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step65149 : Forces 14 118 12 [1,7,0,0,3,0,5,11,9,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step65150 : Forces 14 118 12 [1,7,0,0,3,0,5,0,9,11,10,4,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step34104 : Forces 14 118 11 [1,7,0,0,3,0,5,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step65145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65146⟩, step65147⟩, True.intro⟩, step65148⟩, True.intro⟩, step65149⟩, True.intro⟩, step65150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18122 : Forces 14 118 10 [1,7,0,0,3,0,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step34098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34099⟩, step34100⟩, True.intro⟩, step34101⟩, True.intro⟩, step34102⟩, True.intro⟩, step34103⟩, step34104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34105 : Forces 14 118 11 [1,7,0,0,3,0,5,0,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step65151 : Forces 14 118 12 [1,7,10,0,3,0,5,0,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65152 : Forces 14 118 12 [1,7,10,11,3,0,5,0,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step65153 : Forces 14 118 12 [1,7,10,0,3,11,5,0,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad46d5290712830941478c41852082902),(1,p 0xd96b51544841c2908)] ?_
  decide +kernel

theorem step112110 : Forces 14 118 13 [1,7,10,0,3,0,5,11,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112111 : Forces 14 118 13 [1,7,10,12,3,0,5,11,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112112 : Forces 14 118 13 [1,7,10,0,3,12,5,11,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step112113 : Forces 14 118 13 [1,7,10,0,3,0,5,11,12,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step112114 : Forces 14 118 13 [1,7,10,0,3,0,5,11,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65154 : Forces 14 118 12 [1,7,10,0,3,0,5,11,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112111⟩, True.intro⟩, step112112⟩, True.intro⟩, True.intro⟩, step112113⟩, True.intro⟩, step112114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65155 : Forces 14 118 12 [1,7,10,0,3,0,5,0,11,9,0,4,2] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692e520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step65156 : Forces 14 118 12 [1,7,10,0,3,0,5,0,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34106 : Forces 14 118 11 [1,7,10,0,3,0,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step65151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65152⟩, True.intro⟩, step65153⟩, True.intro⟩, step65154⟩, step65155⟩, True.intro⟩, step65156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34107 : Forces 14 118 11 [1,7,0,10,3,0,5,0,0,9,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a8dae520e4c8314418834518828c2),(513,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step34108 : Forces 14 118 11 [1,7,0,0,3,10,5,0,0,9,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a8daa520e250612828f34518828c2),(385,p 0x365ad4553210710830b1c318818c2),(384,p 0x1b2d6a26890838b1c318818c2)] ?_
  decide +kernel

theorem step65157 : Forces 14 118 12 [1,7,0,0,3,0,5,10,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step112115 : Forces 14 118 13 [1,7,11,0,3,0,5,10,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112116 : Forces 14 118 13 [1,7,11,12,3,0,5,10,0,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step112117 : Forces 14 118 13 [1,7,11,0,3,12,5,10,0,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step112118 : Forces 14 118 13 [1,7,11,0,3,0,5,10,12,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step112119 : Forces 14 118 13 [1,7,11,0,3,0,5,10,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65158 : Forces 14 118 12 [1,7,11,0,3,0,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112116⟩, True.intro⟩, step112117⟩, True.intro⟩, True.intro⟩, step112118⟩, True.intro⟩, step112119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65159 : Forces 14 118 12 [1,7,0,11,3,0,5,10,0,9,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step65160 : Forces 14 118 12 [1,7,0,0,3,11,5,10,0,9,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cb4a0524e252612929134518828c2),(2,p 0x1b356a2e5250292712930f2c518828c2),(4,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step65161 : Forces 14 118 12 [1,7,0,0,3,0,5,10,11,9,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step65162 : Forces 14 118 12 [1,7,0,0,3,0,5,10,0,9,11,4,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step34109 : Forces 14 118 11 [1,7,0,0,3,0,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step65157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65158⟩, step65159⟩, True.intro⟩, step65160⟩, True.intro⟩, True.intro⟩, step65161⟩, True.intro⟩, step65162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34110 : Forces 14 118 11 [1,7,0,0,3,0,5,0,10,9,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a86ad25ca41c992628f34518828c2),(1,p 0x6cd5a86ad254a41c890628d2c518828c2),(1,p 0x365ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step34111 : Forces 14 118 11 [1,7,0,0,3,0,5,0,0,9,10,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18123 : Forces 14 118 10 [1,7,0,0,3,0,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step34105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34106⟩, step34107⟩, True.intro⟩, step34108⟩, True.intro⟩, step34109⟩, step34110⟩, True.intro⟩, step34111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34112 : Forces 14 118 11 [1,7,0,0,3,0,5,0,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step65163 : Forces 14 118 12 [1,7,10,0,3,0,5,0,0,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c831478c41852082902),(2,p 0x36aaa4a0e44731468841842082102),(2,p 0x2a9a6420e3c63142108)] ?_
  decide +kernel

theorem step65164 : Forces 14 118 12 [1,7,10,11,3,0,5,0,0,0,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db5ca41c99062873103186),(2,p 0x36aaa4a0e4473143188),(2,p 0x154d321071e318a)] ?_
  decide +kernel

theorem step65165 : Forces 14 118 12 [1,7,10,0,3,11,5,0,0,0,9,4,2] [] Required := by
  refine priced 20 [(1,p 0x1b553210710830841478c41852082902),(3,p 0x5d34c841c2108),(3,p 0x174c84202108),(3,p 0x154c84202108)] ?_
  decide +kernel

theorem step65166 : Forces 14 118 12 [1,7,10,0,3,0,5,11,0,0,9,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x6d5252812938f1cc5162906),(1666,p 0xaa64a503463142908)] ?_
  decide +kernel

theorem step112120 : Forces 14 118 13 [1,7,10,0,3,0,5,0,11,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step112121 : Forces 14 118 13 [1,7,10,12,3,0,5,0,11,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step112122 : Forces 14 118 13 [1,7,10,0,3,12,5,0,11,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112123 : Forces 14 118 13 [1,7,10,0,3,0,5,12,11,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step112124 : Forces 14 118 13 [1,7,10,0,3,0,5,0,11,12,9,4,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step65167 : Forces 14 118 12 [1,7,10,0,3,0,5,0,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step112120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112121⟩, True.intro⟩, step112122⟩, True.intro⟩, step112123⟩, True.intro⟩, step112124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65168 : Forces 14 118 12 [1,7,10,0,3,0,5,0,0,11,9,4,2] [] Required := by
  refine priced 9998 [(351,p 0xdae520e44831478a41852082902),(175,p 0xdae520e44831468a41852082902),(351,p 0xbaa4a0e44831468a41852082902),(877,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step34113 : Forces 14 118 11 [1,7,10,0,3,0,5,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step65163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65164⟩, True.intro⟩, step65165⟩, True.intro⟩, step65166⟩, step65167⟩, step65168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34114 : Forces 14 118 11 [1,7,0,10,3,0,5,0,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step34115 : Forces 14 118 11 [1,7,0,0,3,10,5,0,0,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step34116 : Forces 14 118 11 [1,7,0,0,3,0,5,10,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step65169 : Forces 14 118 12 [1,7,0,0,3,0,5,0,10,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step112125 : Forces 14 118 13 [1,7,11,0,3,0,5,0,10,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step112126 : Forces 14 118 13 [1,7,11,12,3,0,5,0,10,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step112127 : Forces 14 118 13 [1,7,11,0,3,12,5,0,10,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step167911 : Forces 14 118 15 [1,7,11,0,3,0,5,12,10,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step167912 : Forces 14 118 15 [1,7,11,14,3,0,5,12,10,0,9,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step167913 : Forces 14 118 15 [1,7,11,0,3,14,5,12,10,0,9,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step167914 : Forces 14 118 15 [1,7,11,0,3,0,5,12,10,14,9,4,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step149988 : Forces 14 118 14 [1,7,11,0,3,0,5,12,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step167911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167912⟩, True.intro⟩, step167913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112128 : Forces 14 118 13 [1,7,11,0,3,0,5,12,10,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step149988
  decide +kernel

theorem step112129 : Forces 14 118 13 [1,7,11,0,3,0,5,0,10,12,9,4,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step65170 : Forces 14 118 12 [1,7,11,0,3,0,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step112125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112126⟩, True.intro⟩, step112127⟩, True.intro⟩, step112128⟩, True.intro⟩, step112129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65171 : Forces 14 118 12 [1,7,0,11,3,0,5,0,10,0,9,4,2] [] Required := by
  refine priced 10002 [(114,p 0x1b35492e520e4c9314418834518828c2),(568,p 0x1b35492e520e4c8314398834518828c2),(113,p 0x1b35492a520e4c8314398834518828c2),(228,p 0x1b2d49264a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step65172 : Forces 14 118 12 [1,7,0,0,3,11,5,0,10,0,9,4,2] [] Required := by
  refine priced 10001 [(185,p 0x1b35492e520e250612828f34618830c2),(371,p 0x1b35492e520e250612828f34518828c2),(185,p 0x1b35492a4a0e250612828f34518828c2),(740,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step112130 : Forces 14 118 13 [1,7,0,0,3,0,5,11,10,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step167915 : Forces 14 118 15 [1,7,12,0,3,0,5,11,10,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step167916 : Forces 14 118 15 [1,7,12,14,3,0,5,11,10,0,9,4,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step167917 : Forces 14 118 15 [1,7,12,0,3,14,5,11,10,0,9,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step167918 : Forces 14 118 15 [1,7,12,0,3,0,5,11,10,14,9,4,2] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step149989 : Forces 14 118 14 [1,7,12,0,3,0,5,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step167915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167916⟩, True.intro⟩, step167917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112131 : Forces 14 118 13 [1,7,12,0,3,0,5,11,10,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step149989
  decide +kernel

theorem step112132 : Forces 14 118 13 [1,7,0,12,3,0,5,11,10,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step112133 : Forces 14 118 13 [1,7,0,0,3,12,5,11,10,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112134 : Forces 14 118 13 [1,7,0,0,3,0,5,11,10,12,9,4,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step65173 : Forces 14 118 12 [1,7,0,0,3,0,5,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step112130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112131⟩, step112132⟩, True.intro⟩, step112133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65174 : Forces 14 118 12 [1,7,0,0,3,0,5,0,10,11,9,4,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step34117 : Forces 14 118 11 [1,7,0,0,3,0,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step65169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65170⟩, step65171⟩, True.intro⟩, step65172⟩, True.intro⟩, step65173⟩, True.intro⟩, step65174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34118 : Forces 14 118 11 [1,7,0,0,3,0,5,0,0,10,9,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18124 : Forces 14 118 10 [1,7,0,0,3,0,5,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step34112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34113⟩, step34114⟩, True.intro⟩, step34115⟩, True.intro⟩, step34116⟩, step34117⟩, step34118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8936 : Forces 14 118 9 [1,7,0,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18118⟩, step18119⟩, True.intro⟩, step18120⟩, True.intro⟩, step18121⟩, step18122⟩, step18123⟩, step18124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3725 : Forces 14 118 8 [1,7,0,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step8936
  decide +kernel

end Pure14L118
