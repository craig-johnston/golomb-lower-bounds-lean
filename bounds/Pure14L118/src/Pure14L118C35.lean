import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12522 : Forces 14 118 10 [1,5,0,0,2,0,8,0,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23423 : Forces 14 118 11 [1,5,9,0,2,0,8,0,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step23424 : Forces 14 118 11 [1,5,9,10,2,0,8,0,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step23425 : Forces 14 118 11 [1,5,9,0,2,10,8,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d5290712830941478c41862082902),(715,p 0x36caa99083884182908)] ?_
  decide +kernel

theorem step44006 : Forces 14 118 12 [1,5,9,0,2,0,8,10,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step44007 : Forces 14 118 12 [1,5,9,11,2,0,8,10,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step44008 : Forces 14 118 12 [1,5,9,0,2,11,8,10,0,0,0,4,3] [] Required := by
  refine priced 10006 [(541,p 0x36db25250292712930949488e41862083102),(1891,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step82971 : Forces 14 118 13 [1,5,9,0,2,0,8,10,11,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step82972 : Forces 14 118 13 [1,5,9,12,2,0,8,10,11,0,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step82973 : Forces 14 118 13 [1,5,9,0,2,12,8,10,11,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step130983 : Forces 14 118 14 [1,5,9,0,2,0,8,10,11,12,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step130984 : Forces 14 118 14 [1,5,9,13,2,0,8,10,11,12,0,4,3] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step130985 : Forces 14 118 14 [1,5,9,0,2,13,8,10,11,12,0,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step130986 : Forces 14 118 14 [1,5,9,0,2,0,8,10,11,12,13,4,3] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step82974 : Forces 14 118 13 [1,5,9,0,2,0,8,10,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step130983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130984⟩, True.intro⟩, step130985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82975 : Forces 14 118 13 [1,5,9,0,2,0,8,10,11,0,12,4,3] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48a520528e44831468a41852082902),(2000,p 0x52943463142908),(1333,p 0xa528318c)] ?_
  decide +kernel

theorem step44009 : Forces 14 118 12 [1,5,9,0,2,0,8,10,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step82971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82972⟩, True.intro⟩, step82973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82974⟩, step82975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82976 : Forces 14 118 13 [1,5,9,0,2,0,8,10,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step82977 : Forces 14 118 13 [1,5,9,12,2,0,8,10,0,11,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step82978 : Forces 14 118 13 [1,5,9,0,2,12,8,10,0,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step130987 : Forces 14 118 14 [1,5,9,0,2,0,8,10,12,11,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step130988 : Forces 14 118 14 [1,5,9,13,2,0,8,10,12,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step130989 : Forces 14 118 14 [1,5,9,0,2,13,8,10,12,11,0,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step130990 : Forces 14 118 14 [1,5,9,0,2,0,8,10,12,11,13,4,3] [] Required := by
  refine priced 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step82979 : Forces 14 118 13 [1,5,9,0,2,0,8,10,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step130987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130988⟩, True.intro⟩, step130989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82980 : Forces 14 118 13 [1,5,9,0,2,0,8,10,0,11,12,4,3] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831468a41852082902),(1,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step44010 : Forces 14 118 12 [1,5,9,0,2,0,8,10,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step82976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82977⟩, True.intro⟩, step82978⟩, True.intro⟩, True.intro⟩, step82979⟩, True.intro⟩, step82980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44011 : Forces 14 118 12 [1,5,9,0,2,0,8,10,0,0,11,4,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step23426 : Forces 14 118 11 [1,5,9,0,2,0,8,10,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44007⟩, True.intro⟩, step44008⟩, True.intro⟩, True.intro⟩, step44009⟩, step44010⟩, step44011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44012 : Forces 14 118 12 [1,5,9,0,2,0,8,0,10,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step44013 : Forces 14 118 12 [1,5,9,11,2,0,8,0,10,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step44014 : Forces 14 118 12 [1,5,9,0,2,11,8,0,10,0,0,4,3] [] Required := by
  refine priced 9999 [(645,p 0x36d9aa495290712830941478e41862083102),(323,p 0xdaa52924c841c2908),(322,p 0x36a94a4884202108),(2258,p 0x5ca5284210)] ?_
  decide +kernel

theorem step82981 : Forces 14 118 13 [1,5,9,0,2,0,8,11,10,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step82982 : Forces 14 118 13 [1,5,9,12,2,0,8,11,10,0,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step82983 : Forces 14 118 13 [1,5,9,0,2,12,8,11,10,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step82984 : Forces 14 118 13 [1,5,9,0,2,0,8,11,10,12,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a45ad04c931478c41852082902),(2,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x365ad43c73142908)] ?_
  decide +kernel

theorem step82985 : Forces 14 118 13 [1,5,9,0,2,0,8,11,10,0,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44015 : Forces 14 118 12 [1,5,9,0,2,0,8,11,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step82981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82982⟩, True.intro⟩, step82983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82984⟩, step82985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44016 : Forces 14 118 12 [1,5,9,0,2,0,8,0,10,11,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step44017 : Forces 14 118 12 [1,5,9,0,2,0,8,0,10,0,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23427 : Forces 14 118 11 [1,5,9,0,2,0,8,0,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step44012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44013⟩, True.intro⟩, step44014⟩, True.intro⟩, step44015⟩, True.intro⟩, step44016⟩, step44017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44018 : Forces 14 118 12 [1,5,9,0,2,0,8,0,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step44019 : Forces 14 118 12 [1,5,9,11,2,0,8,0,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step44020 : Forces 14 118 12 [1,5,9,0,2,11,8,0,0,10,0,4,3] [] Required := by
  refine priced 10003 [(455,p 0x366ad46d5290712830941478c41852082902),(454,p 0x366ad45d5250710830841468a41852082902),(455,p 0xd96b5154c841c2908),(909,p 0x2d6b264210)] ?_
  decide +kernel

theorem step82986 : Forces 14 118 13 [1,5,9,0,2,0,8,11,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step82987 : Forces 14 118 13 [1,5,9,12,2,0,8,11,0,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step82988 : Forces 14 118 13 [1,5,9,0,2,12,8,11,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step130991 : Forces 14 118 14 [1,5,9,0,2,0,8,11,12,10,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step130992 : Forces 14 118 14 [1,5,9,13,2,0,8,11,12,10,0,4,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step130993 : Forces 14 118 14 [1,5,9,0,2,13,8,11,12,10,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step130994 : Forces 14 118 14 [1,5,9,0,2,0,8,11,12,10,13,4,3] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step82989 : Forces 14 118 13 [1,5,9,0,2,0,8,11,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step130991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130992⟩, True.intro⟩, step130993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82990 : Forces 14 118 13 [1,5,9,0,2,0,8,11,0,10,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44021 : Forces 14 118 12 [1,5,9,0,2,0,8,11,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step82986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82987⟩, True.intro⟩, step82988⟩, True.intro⟩, True.intro⟩, step82989⟩, True.intro⟩, step82990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44022 : Forces 14 118 12 [1,5,9,0,2,0,8,0,11,10,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step44023 : Forces 14 118 12 [1,5,9,0,2,0,8,0,0,10,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23428 : Forces 14 118 11 [1,5,9,0,2,0,8,0,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44019⟩, True.intro⟩, step44020⟩, True.intro⟩, step44021⟩, step44022⟩, True.intro⟩, step44023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23429 : Forces 14 118 11 [1,5,9,0,2,0,8,0,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12523 : Forces 14 118 10 [1,5,9,0,2,0,8,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23424⟩, True.intro⟩, step23425⟩, True.intro⟩, step23426⟩, step23427⟩, step23428⟩, step23429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12524 : Forces 14 118 10 [1,5,0,9,2,0,8,0,0,0,0,4,3] [] Required := by
  refine priced 9997 [(305,p 0xdb6dae520e4c8314418834618828c2),(458,p 0xdb6dae520e4c8314398834518828c2),(229,p 0xdb6baa4a0e44731439882c518828c2),(153,p 0x6ad64c8420318c),(305,p 0xb5ac4210)] ?_
  decide +kernel

theorem step12525 : Forces 14 118 10 [1,5,0,0,2,9,8,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(52,p 0xdb6db65a0e29061482913c718838c2),(311,p 0xdb6dae520e25061282913c618830c2),(207,p 0xdb6daa520e250612828f34518828c2),(104,p 0xdb6aa6420e210610828d1c318818c2),(932,p 0x36baa990838b1c318818c2)] ?_
  decide +kernel

theorem step23430 : Forces 14 118 11 [1,5,0,0,2,0,8,9,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44024 : Forces 14 118 12 [1,5,10,0,2,0,8,9,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step44025 : Forces 14 118 12 [1,5,10,11,2,0,8,9,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step44026 : Forces 14 118 12 [1,5,10,0,2,11,8,9,0,0,0,4,3] [] Required := by
  refine priced 10006 [(541,p 0x36db25250292712930949488e41862083102),(1891,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step82991 : Forces 14 118 13 [1,5,10,0,2,0,8,9,11,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step82992 : Forces 14 118 13 [1,5,10,12,2,0,8,9,11,0,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step82993 : Forces 14 118 13 [1,5,10,0,2,12,8,9,11,0,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step82994 : Forces 14 118 13 [1,5,10,0,2,0,8,9,11,12,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step82995 : Forces 14 118 13 [1,5,10,0,2,0,8,9,11,0,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44027 : Forces 14 118 12 [1,5,10,0,2,0,8,9,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step82991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82992⟩, True.intro⟩, step82993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82994⟩, step82995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82996 : Forces 14 118 13 [1,5,10,0,2,0,8,9,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step82997 : Forces 14 118 13 [1,5,10,12,2,0,8,9,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step82998 : Forces 14 118 13 [1,5,10,0,2,12,8,9,0,11,0,4,3] [] Required := by
  refine priced 10001 [(222,p 0x1b356a365250292712930949478c41852082902),(445,p 0x6cd5a8a94940949c68a41852082902),(1777,p 0x6ad65494a02908)] ?_
  decide +kernel

theorem step130995 : Forces 14 118 14 [1,5,10,0,2,0,8,9,12,11,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step130996 : Forces 14 118 14 [1,5,10,13,2,0,8,9,12,11,0,4,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step130997 : Forces 14 118 14 [1,5,10,0,2,13,8,9,12,11,0,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step130998 : Forces 14 118 14 [1,5,10,0,2,0,8,9,12,11,13,4,3] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step82999 : Forces 14 118 13 [1,5,10,0,2,0,8,9,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step130995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130996⟩, True.intro⟩, step130997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83000 : Forces 14 118 13 [1,5,10,0,2,0,8,9,0,11,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44028 : Forces 14 118 12 [1,5,10,0,2,0,8,9,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step82996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82997⟩, True.intro⟩, step82998⟩, True.intro⟩, True.intro⟩, step82999⟩, True.intro⟩, step83000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44029 : Forces 14 118 12 [1,5,10,0,2,0,8,9,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23431 : Forces 14 118 11 [1,5,10,0,2,0,8,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44025⟩, True.intro⟩, step44026⟩, True.intro⟩, True.intro⟩, step44027⟩, step44028⟩, step44029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23432 : Forces 14 118 11 [1,5,0,10,2,0,8,9,0,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23433 : Forces 14 118 11 [1,5,0,0,2,10,8,9,0,0,0,4,3] [] Required := by
  refine priced 10003 [(76,p 0x6db6cd4a05a4e29261492913c718838c2),(227,p 0x6db6cc4a0524e29261492913c718838c2),(76,p 0x6db6cc4a0524e292614929134618830c2),(379,p 0x1b6d5292812938d24418820c2),(757,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step23434 : Forces 14 118 11 [1,5,0,0,2,0,8,9,10,0,0,4,3] [] Required := by
  refine priced 5002 [(326,p 0x6db354916a40a51c992628f34518828c2),(109,p 0x6db354916a40a51c992628d2c518828c2),(217,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44030 : Forces 14 118 12 [1,5,0,0,2,0,8,9,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44031 : Forces 14 118 12 [1,5,11,0,2,0,8,9,0,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step44032 : Forces 14 118 12 [1,5,0,11,2,0,8,9,0,10,0,4,3] [] Required := by
  refine priced 9998 [(301,p 0x366ad46cd4a0524e4c8314418834618828c2),(181,p 0x366ad46cb4a0524e4c831441882c518828c2),(120,p 0x366ad46cb4a0524e44831439882c518828c2),(121,p 0x366ad45ca4a04a4e44831439882c518828c2),(241,p 0x366ad45ca4a04a4e44831439882c518820c2),(120,p 0x366ad45ca4a04a4e44731431882c518820c2)] ?_
  decide +kernel

theorem step44033 : Forces 14 118 12 [1,5,0,0,2,11,8,9,0,10,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1b356a325250292712930f2c518828c2),(834,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step44034 : Forces 14 118 12 [1,5,0,0,2,0,8,9,11,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step44035 : Forces 14 118 12 [1,5,0,0,2,0,8,9,0,10,11,4,3] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step23435 : Forces 14 118 11 [1,5,0,0,2,0,8,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44031⟩, step44032⟩, True.intro⟩, step44033⟩, True.intro⟩, True.intro⟩, step44034⟩, True.intro⟩, step44035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23436 : Forces 14 118 11 [1,5,0,0,2,0,8,9,0,0,10,4,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step12526 : Forces 14 118 10 [1,5,0,0,2,0,8,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23431⟩, step23432⟩, True.intro⟩, step23433⟩, True.intro⟩, True.intro⟩, step23434⟩, step23435⟩, step23436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23437 : Forces 14 118 11 [1,5,0,0,2,0,8,0,9,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44036 : Forces 14 118 12 [1,5,10,0,2,0,8,0,9,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step44037 : Forces 14 118 12 [1,5,10,11,2,0,8,0,9,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step44038 : Forces 14 118 12 [1,5,10,0,2,11,8,0,9,0,0,4,3] [] Required := by
  refine priced 9999 [(645,p 0x36d9aa495290712830941478e41862083102),(323,p 0xdaa52924c841c2908),(322,p 0x36a94a4884202108),(2258,p 0x5ca5284210)] ?_
  decide +kernel

theorem step83001 : Forces 14 118 13 [1,5,10,0,2,0,8,11,9,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step83002 : Forces 14 118 13 [1,5,10,12,2,0,8,11,9,0,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step83003 : Forces 14 118 13 [1,5,10,0,2,12,8,11,9,0,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step83004 : Forces 14 118 13 [1,5,10,0,2,0,8,11,9,12,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83005 : Forces 14 118 13 [1,5,10,0,2,0,8,11,9,0,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44039 : Forces 14 118 12 [1,5,10,0,2,0,8,11,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step83001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83002⟩, True.intro⟩, step83003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83004⟩, step83005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44040 : Forces 14 118 12 [1,5,10,0,2,0,8,0,9,11,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step44041 : Forces 14 118 12 [1,5,10,0,2,0,8,0,9,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23438 : Forces 14 118 11 [1,5,10,0,2,0,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step44036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44037⟩, True.intro⟩, step44038⟩, True.intro⟩, step44039⟩, True.intro⟩, step44040⟩, step44041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23439 : Forces 14 118 11 [1,5,0,10,2,0,8,0,9,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6db35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23440 : Forces 14 118 11 [1,5,0,0,2,10,8,0,9,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x6db35492a520e250610828f2c518828c2),(834,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step23441 : Forces 14 118 11 [1,5,0,0,2,0,8,10,9,0,0,4,3] [] Required := by
  refine priced 5002 [(326,p 0x6db354916a40a51c992628f34518828c2),(109,p 0x6db354916a40a51c992628d2c518828c2),(217,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step23442 : Forces 14 118 11 [1,5,0,0,2,0,8,0,9,10,0,4,3] [] Required := by
  refine priced 10000 [(727,p 0x6cd5a86ad25ca41c992628f34518828c2),(182,p 0x6cd5a86ad254941c890628d2c518828c2),(182,p 0x366ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step44042 : Forces 14 118 12 [1,5,0,0,2,0,8,0,9,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44043 : Forces 14 118 12 [1,5,11,0,2,0,8,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44044 : Forces 14 118 12 [1,5,0,11,2,0,8,0,9,0,10,4,3] [] Required := by
  refine priced 10000 [(333,p 0x1b35492e520e4c831439882c518828c2),(667,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step44045 : Forces 14 118 12 [1,5,0,0,2,11,8,0,9,0,10,4,3] [] Required := by
  refine priced 137 [(8,p 0x1b35492e520e250612828f34518828c2),(4,p 0x1b35492a4a0e210610828f2c518828c2),(2,p 0x64a524990838b1c318818c2),(5,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step44046 : Forces 14 118 12 [1,5,0,0,2,0,8,11,9,0,10,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44047 : Forces 14 118 12 [1,5,0,0,2,0,8,0,9,11,10,4,3] [] Required := by
  refine priced 10001 [(248,p 0x64a41c992628f34618828c2),(249,p 0x5ca41c992628f2c518828c2),(404,p 0x54941c890628d2c518828c2),(31,p 0x54841c78e628b1c318818c2),(310,p 0x4c841c78e628b1c318818c2),(93,p 0x4c841c78c628b1c318818c2),(31,p 0x4c841c68c62891c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step23443 : Forces 14 118 11 [1,5,0,0,2,0,8,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step44042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44043⟩, step44044⟩, True.intro⟩, step44045⟩, True.intro⟩, step44046⟩, True.intro⟩, step44047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12527 : Forces 14 118 10 [1,5,0,0,2,0,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step23437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23438⟩, step23439⟩, True.intro⟩, step23440⟩, True.intro⟩, step23441⟩, True.intro⟩, step23442⟩, step23443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23444 : Forces 14 118 11 [1,5,0,0,2,0,8,0,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44048 : Forces 14 118 12 [1,5,10,0,2,0,8,0,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step44049 : Forces 14 118 12 [1,5,10,11,2,0,8,0,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step44050 : Forces 14 118 12 [1,5,10,0,2,11,8,0,0,9,0,4,3] [] Required := by
  refine priced 10003 [(455,p 0x366ad46d5290712830941478c41852082902),(454,p 0x366ad45d5250710830841468a41852082902),(455,p 0xd96b5154c841c2908),(909,p 0x2d6b264210)] ?_
  decide +kernel

theorem step83006 : Forces 14 118 13 [1,5,10,0,2,0,8,11,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83007 : Forces 14 118 13 [1,5,10,12,2,0,8,11,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step83008 : Forces 14 118 13 [1,5,10,0,2,12,8,11,0,9,0,4,3] [] Required := by
  refine priced 10004 [(541,p 0x1b356a365250292712930949478c41852082902),(270,p 0x6cd5a8b94940949c68a41852082902),(811,p 0x365ad45494a02908)] ?_
  decide +kernel

theorem step83009 : Forces 14 118 13 [1,5,10,0,2,0,8,11,12,9,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a45ad04c931478c41852082902),(2,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x365ad43c73142908)] ?_
  decide +kernel

theorem step83010 : Forces 14 118 13 [1,5,10,0,2,0,8,11,0,9,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44051 : Forces 14 118 12 [1,5,10,0,2,0,8,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83007⟩, True.intro⟩, step83008⟩, True.intro⟩, True.intro⟩, step83009⟩, True.intro⟩, step83010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44052 : Forces 14 118 12 [1,5,10,0,2,0,8,0,11,9,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step44053 : Forces 14 118 12 [1,5,10,0,2,0,8,0,0,9,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23445 : Forces 14 118 11 [1,5,10,0,2,0,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44049⟩, True.intro⟩, step44050⟩, True.intro⟩, step44051⟩, step44052⟩, True.intro⟩, step44053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23446 : Forces 14 118 11 [1,5,0,10,2,0,8,0,0,9,0,4,3] [] Required := by
  refine priced 9999 [(88,p 0x6cd5a8dae520e4c831439883c618830c2),(797,p 0x6cd5a8dae520e4c8314398834518828c2),(88,p 0x6cd5a8aa6420e448314398834518828c2)] ?_
  decide +kernel

theorem step23447 : Forces 14 118 11 [1,5,0,0,2,10,8,0,0,9,0,4,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e250612828f34618828c2),(715,p 0x3662d4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step44054 : Forces 14 118 12 [1,5,0,0,2,0,8,10,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83011 : Forces 14 118 13 [1,5,11,0,2,0,8,10,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83012 : Forces 14 118 13 [1,5,11,12,2,0,8,10,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step83013 : Forces 14 118 13 [1,5,11,0,2,12,8,10,0,9,0,4,3] [] Required := by
  refine priced 10004 [(541,p 0x1b356a365250292712930949478c41852082902),(270,p 0x6cd5a8b94940949c68a41852082902),(811,p 0x365ad45494a02908)] ?_
  decide +kernel

theorem step83014 : Forces 14 118 13 [1,5,11,0,2,0,8,10,12,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83015 : Forces 14 118 13 [1,5,11,0,2,0,8,10,0,9,12,4,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step44055 : Forces 14 118 12 [1,5,11,0,2,0,8,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83012⟩, True.intro⟩, step83013⟩, True.intro⟩, True.intro⟩, step83014⟩, True.intro⟩, step83015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44056 : Forces 14 118 12 [1,5,0,11,2,0,8,10,0,9,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step44057 : Forces 14 118 12 [1,5,0,0,2,11,8,10,0,9,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1b356a325250292712930f2c518828c2),(834,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step44058 : Forces 14 118 12 [1,5,0,0,2,0,8,10,11,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step44059 : Forces 14 118 12 [1,5,0,0,2,0,8,10,0,9,11,4,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step23448 : Forces 14 118 11 [1,5,0,0,2,0,8,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44055⟩, step44056⟩, True.intro⟩, step44057⟩, True.intro⟩, True.intro⟩, step44058⟩, True.intro⟩, step44059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23449 : Forces 14 118 11 [1,5,0,0,2,0,8,0,10,9,0,4,3] [] Required := by
  refine priced 10000 [(727,p 0x6cd5a86ad25ca41c992628f34518828c2),(182,p 0x6cd5a86ad254941c890628d2c518828c2),(182,p 0x366ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step23450 : Forces 14 118 11 [1,5,0,0,2,0,8,0,0,9,10,4,3] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12528 : Forces 14 118 10 [1,5,0,0,2,0,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23445⟩, step23446⟩, True.intro⟩, step23447⟩, True.intro⟩, step23448⟩, step23449⟩, True.intro⟩, step23450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23451 : Forces 14 118 11 [1,5,0,0,2,0,8,0,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23452 : Forces 14 118 11 [1,5,10,0,2,0,8,0,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step23453 : Forces 14 118 11 [1,5,0,10,2,0,8,0,0,0,9,4,3] [] Required := by
  refine priced 9999 [(849,p 0x36dae520e4c8314398834518828c2),(94,p 0x36aa6420e448314398834518828c2),(189,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23454 : Forces 14 118 11 [1,5,0,0,2,10,8,0,0,0,9,4,3] [] Required := by
  refine priced 10000 [(714,p 0x36daa520e250612828f34618828c2),(715,p 0x19553210710830b1c318818c2)] ?_
  decide +kernel

theorem step44060 : Forces 14 118 12 [1,5,0,0,2,0,8,10,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44061 : Forces 14 118 12 [1,5,11,0,2,0,8,10,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44062 : Forces 14 118 12 [1,5,0,11,2,0,8,10,0,0,9,4,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step44063 : Forces 14 118 12 [1,5,0,0,2,11,8,10,0,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44064 : Forces 14 118 12 [1,5,0,0,2,0,8,10,11,0,9,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44065 : Forces 14 118 12 [1,5,0,0,2,0,8,10,0,11,9,4,3] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step23455 : Forces 14 118 11 [1,5,0,0,2,0,8,10,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44061⟩, step44062⟩, True.intro⟩, step44063⟩, True.intro⟩, True.intro⟩, step44064⟩, step44065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44066 : Forces 14 118 12 [1,5,0,0,2,0,8,0,10,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44067 : Forces 14 118 12 [1,5,11,0,2,0,8,0,10,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44068 : Forces 14 118 12 [1,5,0,11,2,0,8,0,10,0,9,4,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step44069 : Forces 14 118 12 [1,5,0,0,2,11,8,0,10,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44070 : Forces 14 118 12 [1,5,0,0,2,0,8,11,10,0,9,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44071 : Forces 14 118 12 [1,5,0,0,2,0,8,0,10,11,9,4,3] [] Required := by
  refine priced 10001 [(248,p 0x64a41c992628f34618828c2),(249,p 0x5ca41c992628f2c518828c2),(404,p 0x54941c890628d2c518828c2),(31,p 0x54841c78e628b1c318818c2),(310,p 0x4c841c78e628b1c318818c2),(93,p 0x4c841c78c628b1c318818c2),(31,p 0x4c841c68c62891c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step23456 : Forces 14 118 11 [1,5,0,0,2,0,8,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step44066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44067⟩, step44068⟩, True.intro⟩, step44069⟩, True.intro⟩, step44070⟩, True.intro⟩, step44071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23457 : Forces 14 118 11 [1,5,0,0,2,0,8,0,0,10,9,4,3] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12529 : Forces 14 118 10 [1,5,0,0,2,0,8,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23452⟩, step23453⟩, True.intro⟩, step23454⟩, True.intro⟩, step23455⟩, step23456⟩, step23457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5882 : Forces 14 118 9 [1,5,0,0,2,0,8,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12523⟩, step12524⟩, True.intro⟩, step12525⟩, True.intro⟩, step12526⟩, step12527⟩, step12528⟩, step12529⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
