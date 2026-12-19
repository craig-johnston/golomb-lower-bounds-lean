import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6838 : Forces 14 118 9 [1,3,0,0,5,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step6839 : Forces 14 118 9 [1,3,8,0,5,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xdb66a925d54c931478c41862083102),(3,p 0xdb65a9255344731468a41852082902),(8,p 0x5ca52889e318c),(1,p 0xb5ac89e318c),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step6840 : Forces 14 118 9 [1,3,0,8,5,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 9998 [(690,p 0xdb66a925d54c8314398834518828c2),(344,p 0xdb65a9255344831439882c518828c2),(345,p 0xc5ac89e318c)] ?_
  decide +kernel

theorem step6841 : Forces 14 118 9 [1,3,0,0,5,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 10003 [(333,p 0xdb66a926d524e612728f34618830c2),(334,p 0xdb66a925d524e612728f34618830c2),(666,p 0xdae52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step27346 : Forces 14 118 11 [1,3,0,0,5,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50456 : Forces 14 118 12 [1,3,10,0,5,0,8,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step50457 : Forces 14 118 12 [1,3,10,11,5,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step89003 : Forces 14 118 13 [1,3,10,0,5,11,8,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step89004 : Forces 14 118 13 [1,3,10,12,5,11,8,0,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step89005 : Forces 14 118 13 [1,3,10,0,5,11,8,12,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step89006 : Forces 14 118 13 [1,3,10,0,5,11,8,0,6,12,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab497290712830941478c41862083102),(1539,p 0xb5ac4210),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step89007 : Forces 14 118 13 [1,3,10,0,5,11,8,0,6,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step50458 : Forces 14 118 12 [1,3,10,0,5,11,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step89003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89005⟩, True.intro⟩, step89006⟩, step89007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89008 : Forces 14 118 13 [1,3,10,0,5,0,8,11,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89009 : Forces 14 118 13 [1,3,10,12,5,0,8,11,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89010 : Forces 14 118 13 [1,3,10,0,5,12,8,11,6,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89011 : Forces 14 118 13 [1,3,10,0,5,0,8,11,6,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step89012 : Forces 14 118 13 [1,3,10,0,5,0,8,11,6,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step50459 : Forces 14 118 12 [1,3,10,0,5,0,8,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step89008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89009⟩, True.intro⟩, step89010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89011⟩, step89012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89013 : Forces 14 118 13 [1,3,10,0,5,0,8,0,6,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89014 : Forces 14 118 13 [1,3,10,12,5,0,8,0,6,11,0,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89015 : Forces 14 118 13 [1,3,10,0,5,12,8,0,6,11,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step89016 : Forces 14 118 13 [1,3,10,0,5,0,8,12,6,11,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0x318c)] ?_
  decide +kernel

theorem step89017 : Forces 14 118 13 [1,3,10,0,5,0,8,0,6,11,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831468a41852082902),(278,p 0x2a4a0e44731468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step50460 : Forces 14 118 12 [1,3,10,0,5,0,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step89013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89014⟩, True.intro⟩, step89015⟩, True.intro⟩, step89016⟩, True.intro⟩, True.intro⟩, step89017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89018 : Forces 14 118 13 [1,3,10,0,5,0,8,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89019 : Forces 14 118 13 [1,3,10,12,5,0,8,0,6,0,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step89020 : Forces 14 118 13 [1,3,10,0,5,12,8,0,6,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step89021 : Forces 14 118 13 [1,3,10,0,5,0,8,12,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step89022 : Forces 14 118 13 [1,3,10,0,5,0,8,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step50461 : Forces 14 118 12 [1,3,10,0,5,0,8,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step89018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89019⟩, True.intro⟩, step89020⟩, True.intro⟩, step89021⟩, True.intro⟩, step89022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27347 : Forces 14 118 11 [1,3,10,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step50456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50457⟩, True.intro⟩, step50458⟩, True.intro⟩, step50459⟩, True.intro⟩, step50460⟩, step50461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27348 : Forces 14 118 11 [1,3,0,10,5,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(167,p 0x6db35492e520e4c9314418834618830c2),(500,p 0x6db35492e520e4c8314398834518828c2),(166,p 0x6db35492a4a0e4c831439882c518828c2),(167,p 0x6db2d492a4a0e44731439882c518828c2),(667,p 0xb5ac4210)] ?_
  decide +kernel

theorem step27349 : Forces 14 118 11 [1,3,0,0,5,10,8,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35492e520e250612828f34618830c2),(357,p 0x6db35492e520e250612828f34518828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step50462 : Forces 14 118 12 [1,3,0,0,5,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89023 : Forces 14 118 13 [1,3,11,0,5,0,8,10,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89024 : Forces 14 118 13 [1,3,11,12,5,0,8,10,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step89025 : Forces 14 118 13 [1,3,11,0,5,12,8,10,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step89026 : Forces 14 118 13 [1,3,11,0,5,0,8,10,6,12,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step133959 : Forces 14 118 14 [1,3,11,0,5,0,8,10,6,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step133960 : Forces 14 118 14 [1,3,11,13,5,0,8,10,6,0,12,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step133961 : Forces 14 118 14 [1,3,11,0,5,13,8,10,6,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step133962 : Forces 14 118 14 [1,3,11,0,5,0,8,10,6,13,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step89027 : Forces 14 118 13 [1,3,11,0,5,0,8,10,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step133959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133960⟩, True.intro⟩, step133961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50463 : Forces 14 118 12 [1,3,11,0,5,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step89023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89024⟩, True.intro⟩, step89025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89026⟩, step89027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50464 : Forces 14 118 12 [1,3,0,11,5,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50465 : Forces 14 118 12 [1,3,0,0,5,11,8,10,6,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step50466 : Forces 14 118 12 [1,3,0,0,5,0,8,10,6,11,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50467 : Forces 14 118 12 [1,3,0,0,5,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27350 : Forces 14 118 11 [1,3,0,0,5,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step50462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50463⟩, step50464⟩, True.intro⟩, step50465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50466⟩, step50467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50468 : Forces 14 118 12 [1,3,0,0,5,0,8,0,6,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89028 : Forces 14 118 13 [1,3,11,0,5,0,8,0,6,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89029 : Forces 14 118 13 [1,3,11,12,5,0,8,0,6,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step133963 : Forces 14 118 14 [1,3,11,0,5,12,8,0,6,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step133964 : Forces 14 118 14 [1,3,11,13,5,12,8,0,6,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step133965 : Forces 14 118 14 [1,3,11,0,5,12,8,13,6,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a468a41852082902)] ?_
  decide +kernel

theorem step133966 : Forces 14 118 14 [1,3,11,0,5,12,8,0,6,10,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step89030 : Forces 14 118 13 [1,3,11,0,5,12,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step133963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133965⟩, True.intro⟩, True.intro⟩, step133966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89031 : Forces 14 118 13 [1,3,11,0,5,0,8,12,6,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x1b356a1ab48d5a05ace54a31488c41862083102),(3,p 0xd9ab50d5a45ad04c931468a41852082902),(1,p 0x6cd5a85ad244831468a41852082902)] ?_
  decide +kernel

theorem step89032 : Forces 14 118 13 [1,3,11,0,5,0,8,0,6,10,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831468a41852082902),(278,p 0x2a4a0e44731468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step50469 : Forces 14 118 12 [1,3,11,0,5,0,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step89028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89029⟩, True.intro⟩, step89030⟩, True.intro⟩, step89031⟩, True.intro⟩, True.intro⟩, step89032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50470 : Forces 14 118 12 [1,3,0,11,5,0,8,0,6,10,0,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step50471 : Forces 14 118 12 [1,3,0,0,5,11,8,0,6,10,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step50472 : Forces 14 118 12 [1,3,0,0,5,0,8,11,6,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50473 : Forces 14 118 12 [1,3,0,0,5,0,8,0,6,10,11,7,2] [] Required := by
  refine priced 10000 [(294,p 0x5ca41c990628f34518828c2),(294,p 0x5ca41c990628f2c518828c2),(294,p 0x54a41c890628d2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27351 : Forces 14 118 11 [1,3,0,0,5,0,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step50468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50469⟩, step50470⟩, True.intro⟩, step50471⟩, True.intro⟩, step50472⟩, True.intro⟩, True.intro⟩, step50473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50474 : Forces 14 118 12 [1,3,0,0,5,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89033 : Forces 14 118 13 [1,3,11,0,5,0,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89034 : Forces 14 118 13 [1,3,11,12,5,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89035 : Forces 14 118 13 [1,3,11,0,5,12,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step133967 : Forces 14 118 14 [1,3,11,0,5,0,8,12,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step133968 : Forces 14 118 14 [1,3,11,13,5,0,8,12,6,0,10,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133969 : Forces 14 118 14 [1,3,11,0,5,13,8,12,6,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step133970 : Forces 14 118 14 [1,3,11,0,5,0,8,12,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step89036 : Forces 14 118 13 [1,3,11,0,5,0,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step133967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133968⟩, True.intro⟩, step133969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89037 : Forces 14 118 13 [1,3,11,0,5,0,8,0,6,12,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step50475 : Forces 14 118 12 [1,3,11,0,5,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step89033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89034⟩, True.intro⟩, step89035⟩, True.intro⟩, step89036⟩, True.intro⟩, step89037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89038 : Forces 14 118 13 [1,3,0,11,5,0,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89039 : Forces 14 118 13 [1,3,12,11,5,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step89040 : Forces 14 118 13 [1,3,0,11,5,12,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step133971 : Forces 14 118 14 [1,3,0,11,5,0,8,12,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133972 : Forces 14 118 14 [1,3,13,11,5,0,8,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133973 : Forces 14 118 14 [1,3,0,11,5,13,8,12,6,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step133974 : Forces 14 118 14 [1,3,0,11,5,0,8,12,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step89041 : Forces 14 118 13 [1,3,0,11,5,0,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step133971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133972⟩, True.intro⟩, True.intro⟩, step133973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89042 : Forces 14 118 13 [1,3,0,11,5,0,8,0,6,12,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step50476 : Forces 14 118 12 [1,3,0,11,5,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step89038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89039⟩, True.intro⟩, True.intro⟩, step89040⟩, True.intro⟩, step89041⟩, True.intro⟩, step89042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50477 : Forces 14 118 12 [1,3,0,0,5,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step50478 : Forces 14 118 12 [1,3,0,0,5,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step50479 : Forces 14 118 12 [1,3,0,0,5,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27352 : Forces 14 118 11 [1,3,0,0,5,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step50474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50475⟩, step50476⟩, True.intro⟩, step50477⟩, True.intro⟩, step50478⟩, True.intro⟩, step50479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14323 : Forces 14 118 10 [1,3,0,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step27346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27347⟩, step27348⟩, True.intro⟩, step27349⟩, True.intro⟩, step27350⟩, True.intro⟩, step27351⟩, step27352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6842 : Forces 14 118 9 [1,3,0,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14323
  decide +kernel

theorem step27353 : Forces 14 118 11 [1,3,0,0,5,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step27354 : Forces 14 118 11 [1,3,10,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step27355 : Forces 14 118 11 [1,3,0,10,5,0,0,8,6,0,0,7,2] [] Required := by
  refine priced 9997 [(392,p 0x6db35491aa4154c9314418834618830c2),(196,p 0x6db354916a4154c831439882c518828c2),(392,p 0x6db2d4914a41344831431882c518828c2),(589,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27356 : Forces 14 118 11 [1,3,0,0,5,10,0,8,6,0,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x6db35491aa41524e612728f34618830c2),(1,p 0x6db354916a41524e612728f34518828c2),(1,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step50480 : Forces 14 118 12 [1,3,0,0,5,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step50481 : Forces 14 118 12 [1,3,11,0,5,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step50482 : Forces 14 118 12 [1,3,0,11,5,0,10,8,6,0,0,7,2] [] Required := by
  refine priced 10003 [(769,p 0x36d9aa48b520528e4c9314398834518828c2),(257,p 0x1b64b524529044731431882c518828c2)] ?_
  decide +kernel

theorem step50483 : Forces 14 118 12 [1,3,0,0,5,11,10,8,6,0,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step50484 : Forces 14 118 12 [1,3,0,0,5,0,10,8,6,11,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50485 : Forces 14 118 12 [1,3,0,0,5,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27357 : Forces 14 118 11 [1,3,0,0,5,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step50480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50481⟩, step50482⟩, True.intro⟩, step50483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50484⟩, step50485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27358 : Forces 14 118 11 [1,3,0,0,5,0,0,8,6,10,0,7,2] [] Required := by
  refine priced 9999 [(253,p 0x6cd5a86ad235682ea94629134618830c2),(63,p 0x6cd5a86ad235682aa92628f34518828c2),(127,p 0x6cd5a86ad235682a990628f34518828c2),(190,p 0x6cd5a86ad22d682a990628f34518828c2),(253,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step50486 : Forces 14 118 12 [1,3,0,0,5,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50487 : Forces 14 118 12 [1,3,11,0,5,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step50488 : Forces 14 118 12 [1,3,0,11,5,0,0,8,6,0,10,7,2] [] Required := by
  refine priced 9999 [(204,p 0x1b35491aa4154c9314418834618830c2),(204,p 0x1b354916a4154c9314398834518828c2),(408,p 0x1b354916a4154c831439882c518828c2),(613,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step50489 : Forces 14 118 12 [1,3,0,0,5,11,0,8,6,0,10,7,2] [] Required := by
  refine priced 9999 [(357,p 0x1b35491aa41524e612728f34618830c2),(357,p 0x1b354916a41524e612728f34518828c2),(715,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step50490 : Forces 14 118 12 [1,3,0,0,5,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step50491 : Forces 14 118 12 [1,3,0,0,5,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27359 : Forces 14 118 11 [1,3,0,0,5,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step50486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50487⟩, step50488⟩, True.intro⟩, step50489⟩, step50490⟩, True.intro⟩, True.intro⟩, step50491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14324 : Forces 14 118 10 [1,3,0,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step27353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27354⟩, step27355⟩, True.intro⟩, step27356⟩, step27357⟩, True.intro⟩, True.intro⟩, step27358⟩, step27359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6843 : Forces 14 118 9 [1,3,0,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14324
  decide +kernel

theorem step6844 : Forces 14 118 9 [1,3,0,0,5,0,0,0,6,8,0,7,2] [] Required := by
  refine priced 10001 [(118,p 0xd9ab50d5a4daea94628f34618830c2),(470,p 0xd9ab50d5a4baa990628f34518828c2),(353,p 0xd9ab50d5a4aaa990628d2c518828c2),(118,p 0x6cb5a899e78e62891c318818c2),(117,p 0xb5ac79a318a1c318818c2)] ?_
  decide +kernel

theorem step27360 : Forces 14 118 11 [1,3,0,0,5,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step27361 : Forces 14 118 11 [1,3,10,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine priced 10003 [(667,p 0x366a9255344731468a41852082902),(2000,p 0x52944cf3463142108),(2000,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step27362 : Forces 14 118 11 [1,3,0,10,5,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27363 : Forces 14 118 11 [1,3,0,0,5,10,0,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step50492 : Forces 14 118 12 [1,3,0,0,5,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50493 : Forces 14 118 12 [1,3,11,0,5,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step89043 : Forces 14 118 13 [1,3,0,11,5,0,10,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89044 : Forces 14 118 13 [1,3,12,11,5,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89045 : Forces 14 118 13 [1,3,0,11,5,12,10,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step133975 : Forces 14 118 14 [1,3,0,11,5,0,10,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133976 : Forces 14 118 14 [1,3,13,11,5,0,10,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133977 : Forces 14 118 14 [1,3,0,11,5,13,10,12,6,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step133978 : Forces 14 118 14 [1,3,0,11,5,0,10,12,6,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step89046 : Forces 14 118 13 [1,3,0,11,5,0,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133976⟩, True.intro⟩, True.intro⟩, step133977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89047 : Forces 14 118 13 [1,3,0,11,5,0,10,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step50494 : Forces 14 118 12 [1,3,0,11,5,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step89043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89044⟩, True.intro⟩, True.intro⟩, step89045⟩, True.intro⟩, step89046⟩, True.intro⟩, step89047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89048 : Forces 14 118 13 [1,3,0,0,5,11,10,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89049 : Forces 14 118 13 [1,3,12,0,5,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89050 : Forces 14 118 13 [1,3,0,12,5,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133979 : Forces 14 118 14 [1,3,0,0,5,11,10,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step133980 : Forces 14 118 14 [1,3,13,0,5,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133981 : Forces 14 118 14 [1,3,0,13,5,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133982 : Forces 14 118 14 [1,3,0,0,5,11,10,12,6,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step89051 : Forces 14 118 13 [1,3,0,0,5,11,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133980⟩, step133981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89052 : Forces 14 118 13 [1,3,0,0,5,11,10,0,6,12,8,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step50495 : Forces 14 118 12 [1,3,0,0,5,11,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step89048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89049⟩, step89050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89051⟩, True.intro⟩, step89052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50496 : Forces 14 118 12 [1,3,0,0,5,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step50497 : Forces 14 118 12 [1,3,0,0,5,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step27364 : Forces 14 118 11 [1,3,0,0,5,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step50492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50493⟩, step50494⟩, True.intro⟩, step50495⟩, True.intro⟩, step50496⟩, True.intro⟩, step50497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50498 : Forces 14 118 12 [1,3,0,0,5,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50499 : Forces 14 118 12 [1,3,11,0,5,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50500 : Forces 14 118 12 [1,3,0,11,5,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50501 : Forces 14 118 12 [1,3,0,0,5,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89053 : Forces 14 118 13 [1,3,0,0,5,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89054 : Forces 14 118 13 [1,3,12,0,5,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89055 : Forces 14 118 13 [1,3,0,12,5,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89056 : Forces 14 118 13 [1,3,0,0,5,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89057 : Forces 14 118 13 [1,3,0,0,5,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step50502 : Forces 14 118 12 [1,3,0,0,5,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step89053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89054⟩, step89055⟩, True.intro⟩, step89056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50503 : Forces 14 118 12 [1,3,0,0,5,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step27365 : Forces 14 118 11 [1,3,0,0,5,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step50498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50499⟩, step50500⟩, True.intro⟩, step50501⟩, step50502⟩, True.intro⟩, True.intro⟩, step50503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27366 : Forces 14 118 11 [1,3,0,0,5,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step14325 : Forces 14 118 10 [1,3,0,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step27360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27361⟩, step27362⟩, True.intro⟩, step27363⟩, step27364⟩, step27365⟩, True.intro⟩, step27366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6845 : Forces 14 118 9 [1,3,0,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14325
  decide +kernel

theorem step3047 : Forces 14 118 8 [1,3,0,0,5,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step6838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6839⟩, step6840⟩, True.intro⟩, step6841⟩, step6842⟩, step6843⟩, True.intro⟩, step6844⟩, step6845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3048 : Forces 14 118 8 [1,3,0,0,5,0,0,0,0,6,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa990628f34518828c2),(2,p 0x6db356a2aaa688e628d24418820c2),(2,p 0x1b356b269a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3049 : Forces 14 118 8 [1,3,7,0,5,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9ab51b5d54c831478c41852082902),(289,p 0x36d9ab51b5d544831468c41852082902),(673,p 0x36d9ab51755344831468a41852082902),(288,p 0x6cb5acaa289e318a),(289,p 0x6cb5acaa279a318a),(288,p 0x6cb5ac9a279a318a),(577,p 0x6cb5ac9a239ce)] ?_
  decide +kernel

theorem step3050 : Forces 14 118 8 [1,3,0,7,5,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9ab51b5d54c8314398834518828c2),(167,p 0x36d9ab517551448314398834518828c2),(83,p 0x6d92d6a2279a318a)] ?_
  decide +kernel

theorem step6846 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,6,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5d524e610728f34518828c2),(2,p 0x36d9ab51555320e60e728d24418820c2),(2,p 0x6cd5ac9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6847 : Forces 14 118 9 [1,3,8,0,5,7,0,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step6848 : Forces 14 118 9 [1,3,0,8,5,7,0,0,0,6,0,0,2] [] Required := by
  refine priced 82 [(1,p 0x1b6cd5a8daea92730839439c834618830c2),(6,p 0x1b6cd5a8daea92730839439c834518828c2),(1,p 0x1b6cd5a8baa890730839439c834518828c2)] ?_
  decide +kernel

theorem step6849 : Forces 14 118 9 [1,3,0,0,5,7,8,0,0,6,0,0,2] [] Required := by
  refine priced 10007 [(74,p 0x1b6cd5a8db66a0e2d061682913c718838c2),(445,p 0x1b6cd5a8dae5a0e29061482913c718838c2),(296,p 0x6db356a2a990838b1c318818c2),(148,p 0x6db356a2a890838b1c318818c2),(296,p 0x6db2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step14326 : Forces 14 118 10 [1,3,0,0,5,7,0,8,0,6,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14327 : Forces 14 118 10 [1,3,9,0,5,7,0,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14328 : Forces 14 118 10 [1,3,0,9,5,7,0,8,0,6,0,0,2] [] Required := by
  refine priced 82 [(1,p 0xdb66ad46cb4a0a92730839439c834618830c2),(6,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0xdb66ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step14329 : Forces 14 118 10 [1,3,0,0,5,7,9,8,0,6,0,0,2] [] Required := by
  refine priced 10001 [(427,p 0xdb66ad46cc4a05a4e29261492913c718838c2),(171,p 0x36d9ab517292812938d24418820c2),(200,p 0x36d9ab515292812938d24418820c2),(171,p 0x36d9ab515292812938d1c318818c2),(285,p 0x6cb5ac4a521c318818c2),(1168,p 0x365ad6)] ?_
  decide +kernel

theorem step14330 : Forces 14 118 10 [1,3,0,0,5,7,0,8,9,6,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66ad4356916b41524e610728f34518828c2),(217,p 0x6cd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step14331 : Forces 14 118 10 [1,3,0,0,5,7,0,8,0,6,9,0,2] [] Required := by
  refine priced 10000 [(192,p 0xd9ac58d628d9a941728e612729134618830c2),(577,p 0xd9ac58d628c96941320e610728d2c518828c2),(193,p 0xd9ac58d628b94941320e610728d2c418820c2),(384,p 0xd9ac58d628a92941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step27367 : Forces 14 118 11 [1,3,0,0,5,7,0,8,0,6,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27368 : Forces 14 118 11 [1,3,10,0,5,7,0,8,0,6,0,9,2] [] Required := by
  refine priced 9998 [(500,p 0x366ad46cb4a0a94730939488c41862083102),(333,p 0x366ad45ca4a0990730839468a41852082902),(1167,p 0x16b5894a439ce),(333,p 0xb5ac4a52),(1167,p 0x5ad6)] ?_
  decide +kernel

theorem step27369 : Forces 14 118 11 [1,3,0,10,5,7,0,8,0,6,0,9,2] [] Required := by
  refine priced 10003 [(171,p 0x366ad46cd4a0a92730839441c834618830c2),(256,p 0x366ad46cb4a0a92730839441c834518828c2),(342,p 0x366ad46cb4a0a90730839439c82c518828c2),(257,p 0x366ad45ca4a0990730839439c82c518828c2),(171,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27370 : Forces 14 118 11 [1,3,0,0,5,7,10,8,0,6,0,9,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cd4a05a4e292614929344718838c2),(541,p 0xd9ab515292812938d24418820c2),(811,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step27371 : Forces 14 118 11 [1,3,0,0,5,7,0,8,10,6,0,9,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435691ab41524e612728f34618830c2),(1,p 0x366ad4356916b41524e612728f34518828c2),(1,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step27372 : Forces 14 118 11 [1,3,0,0,5,7,0,8,0,6,10,9,2] [] Required := by
  refine priced 10001 [(213,p 0xd98941524e610728f34618830c2),(425,p 0xb94941120e610728d2c418820c2),(1064,p 0xb94941120e60e728d24318818c2),(213,p 0x18c6)] ?_
  decide +kernel

theorem step14332 : Forces 14 118 10 [1,3,0,0,5,7,0,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step27367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27368⟩, step27369⟩, True.intro⟩, True.intro⟩, step27370⟩, True.intro⟩, step27371⟩, True.intro⟩, step27372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6850 : Forces 14 118 9 [1,3,0,0,5,7,0,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14327⟩, step14328⟩, True.intro⟩, True.intro⟩, step14329⟩, True.intro⟩, step14330⟩, True.intro⟩, step14331⟩, step14332⟩, True.intro⟩
  decide +kernel

theorem step6851 : Forces 14 118 9 [1,3,0,0,5,7,0,0,8,6,0,0,2] [] Required := by
  refine priced 9998 [(230,p 0x1b6cd5a86ad26d528e612728f34618830c2),(625,p 0x1b6cd5a86ad25d524e610728f34518828c2),(66,p 0x1b6cd5a85ad25511ce60e728b1c318818c2),(263,p 0x1b5cb5a889e39cc1c318818c2)] ?_
  decide +kernel

theorem step6852 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,6,8,0,2] [] Required := by
  refine priced 10002 [(263,p 0x1b358b1ac51b5d524e610729134618830c2),(351,p 0x1b358b1ac51b5d524e610728f34518828c2),(439,p 0x1b358b1ac51755120e60e728d24318818c2),(351,p 0x1b358b1ac5154d11ce60e728b1c318818c2),(175,p 0xd63042101c318818c2)] ?_
  decide +kernel

theorem step14333 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,6,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step14334 : Forces 14 118 10 [1,3,9,0,5,7,0,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14335 : Forces 14 118 10 [1,3,0,9,5,7,0,0,0,6,0,8,2] [] Required := by
  refine priced 9998 [(215,p 0x6cd5a8db6a94730939449c83c618830c2),(24,p 0x6cd5a8db2992730839441c83c618830c2),(383,p 0x6cd5a8db2992730839441c834618830c2),(24,p 0x6cd5a8daa992730839441c834618830c2),(143,p 0x6cd5a8daa990730839439c834518828c2),(144,p 0x366ad455344839839ca24318818c2),(287,p 0x316b2689e39cc)] ?_
  decide +kernel

theorem step14336 : Forces 14 118 10 [1,3,0,0,5,7,9,0,0,6,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step50504 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,6,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50505 : Forces 14 118 12 [1,3,11,0,5,7,0,9,0,6,0,8,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94730939478c41862083102),(3,p 0x366ad45ca4a0990730839468a41852082902),(7,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step50506 : Forces 14 118 12 [1,3,0,11,5,7,0,9,0,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step50507 : Forces 14 118 12 [1,3,0,0,5,7,11,9,0,6,0,8,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cb4a0524e292612929134618830c2),(277,p 0x6cd5a8a94940d24318818c2),(556,p 0x6cc5a8a92940b1c318818c2),(555,p 0x18c6)] ?_
  decide +kernel

theorem step50508 : Forces 14 118 12 [1,3,0,0,5,7,0,9,11,6,0,8,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step50509 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,6,11,8,2] [] Required := by
  refine priced 10000 [(333,p 0xd98941524e610728f34618830c2),(334,p 0xb94941120e610728d2c418820c2),(666,p 0xb94941120e60e728d24318818c2),(334,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step27373 : Forces 14 118 11 [1,3,0,0,5,7,0,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step50504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50505⟩, step50506⟩, True.intro⟩, True.intro⟩, step50507⟩, True.intro⟩, step50508⟩, True.intro⟩, step50509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14337 : Forces 14 118 10 [1,3,0,0,5,7,0,9,0,6,0,8,2] [] Required := by
  refine advance 11 13 ?_ step27373
  decide +kernel

theorem step14338 : Forces 14 118 10 [1,3,0,0,5,7,0,0,9,6,0,8,2] [] Required := by
  refine priced 10005 [(174,p 0x6cd5a86ad26d728e614728f34618830c2),(696,p 0x6cd5a86ad25d524e610728f34518828c2),(87,p 0x6cd5a85ad244f1ce60e72891c318818c2),(173,p 0xb5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step14339 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,6,9,8,2] [] Required := by
  refine priced 10001 [(217,p 0x1b6d524e610728f34618830c2),(218,p 0x1b5d320e610728f34518828c2),(1304,p 0x154d11ce60e728d1c318818c2),(435,p 0xaa678e730b1c318818c2),(869,p 0x4210)] ?_
  decide +kernel

theorem step6853 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step14333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14334⟩, step14335⟩, True.intro⟩, True.intro⟩, step14336⟩, step14337⟩, step14338⟩, True.intro⟩, step14339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3051 : Forces 14 118 8 [1,3,0,0,5,7,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step6846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6847⟩, step6848⟩, True.intro⟩, True.intro⟩, step6849⟩, step6850⟩, step6851⟩, True.intro⟩, step6852⟩, step6853⟩, True.intro⟩
  decide +kernel

end Pure14L118
