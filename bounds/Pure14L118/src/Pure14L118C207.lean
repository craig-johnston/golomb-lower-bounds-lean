import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27612 : Forces 14 118 11 [1,3,0,0,5,0,0,0,7,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step51100 : Forces 14 118 12 [1,3,10,0,5,0,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step51101 : Forces 14 118 12 [1,3,10,11,5,0,0,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step51102 : Forces 14 118 12 [1,3,10,0,5,11,0,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step89818 : Forces 14 118 13 [1,3,10,0,5,0,11,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89819 : Forces 14 118 13 [1,3,10,12,5,0,11,0,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step89820 : Forces 14 118 13 [1,3,10,0,5,12,11,0,7,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab497290712830841478c41862083102),(2308,p 0xb5ac4210)] ?_
  decide +kernel

theorem step89821 : Forces 14 118 13 [1,3,10,0,5,0,11,12,7,9,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244831468a41852082902),(1482,p 0x318c)] ?_
  decide +kernel

theorem step89822 : Forces 14 118 13 [1,3,10,0,5,0,11,0,7,9,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51103 : Forces 14 118 12 [1,3,10,0,5,0,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step89818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89819⟩, True.intro⟩, step89820⟩, True.intro⟩, step89821⟩, True.intro⟩, True.intro⟩, step89822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51104 : Forces 14 118 12 [1,3,10,0,5,0,0,11,7,9,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad435691ab41554931478c41862083102),(454,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step51105 : Forces 14 118 12 [1,3,10,0,5,0,0,0,7,9,11,6,2] [] Required := by
  refine priced 10001 [(517,p 0x5d54c831478c41852082902),(62,p 0x55344831478a41852082902),(27,p 0x55344731468a41852082902),(418,p 0x55344731468841842082102),(27,p 0x4d33c731468841842082102),(10,p 0x4d13c63143108),(99,p 0x4d13c63142908),(275,p 0x4d13c63142108),(89,p 0x4d13463142108),(10,p 0x114463182108),(179,p 0x113c63182108)] ?_
  decide +kernel

theorem step27613 : Forces 14 118 11 [1,3,10,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step51100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51101⟩, True.intro⟩, step51102⟩, step51103⟩, step51104⟩, True.intro⟩, True.intro⟩, step51105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27614 : Forces 14 118 11 [1,3,0,10,5,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step51106 : Forces 14 118 12 [1,3,0,0,5,10,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51107 : Forces 14 118 12 [1,3,11,0,5,10,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51108 : Forces 14 118 12 [1,3,0,11,5,10,0,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step89823 : Forces 14 118 13 [1,3,0,0,5,10,11,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89824 : Forces 14 118 13 [1,3,12,0,5,10,11,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step89825 : Forces 14 118 13 [1,3,0,12,5,10,11,0,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89826 : Forces 14 118 13 [1,3,0,0,5,10,11,12,7,9,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89827 : Forces 14 118 13 [1,3,0,0,5,10,11,0,7,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step51109 : Forces 14 118 12 [1,3,0,0,5,10,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step89823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89824⟩, step89825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89826⟩, True.intro⟩, True.intro⟩, step89827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51110 : Forces 14 118 12 [1,3,0,0,5,10,0,11,7,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51111 : Forces 14 118 12 [1,3,0,0,5,10,0,0,7,9,11,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step27615 : Forces 14 118 11 [1,3,0,0,5,10,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step51106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51107⟩, step51108⟩, True.intro⟩, True.intro⟩, step51109⟩, step51110⟩, True.intro⟩, True.intro⟩, step51111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51112 : Forces 14 118 12 [1,3,0,0,5,0,10,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89828 : Forces 14 118 13 [1,3,11,0,5,0,10,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89829 : Forces 14 118 13 [1,3,11,12,5,0,10,0,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step134348 : Forces 14 118 14 [1,3,11,0,5,12,10,0,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134349 : Forces 14 118 14 [1,3,11,13,5,12,10,0,7,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step186441 : Forces 14 118 19 [1,3,11,0,5,12,10,13,7,9,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186442 : Forces 14 118 19 [1,3,11,18,5,12,10,13,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 10 29 ?_
  decide +kernel

theorem step186443 : Forces 14 118 19 [1,3,11,0,5,12,10,13,7,9,18,6,2] [] Required := by
  refine collision 5 8 9 13 35 ?_
  decide +kernel

theorem step184992 : Forces 14 118 18 [1,3,11,0,5,12,10,13,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step186441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180974 : Forces 14 118 17 [1,3,11,0,5,12,10,13,7,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step184992
  decide +kernel

theorem step174036 : Forces 14 118 16 [1,3,11,0,5,12,10,13,7,9,0,6,2] [] Required := by
  refine advance 8 10 ?_ step180974
  decide +kernel

theorem step161372 : Forces 14 118 15 [1,3,11,0,5,12,10,13,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174036
  decide +kernel

theorem step134350 : Forces 14 118 14 [1,3,11,0,5,12,10,13,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161372
  decide +kernel

theorem step134351 : Forces 14 118 14 [1,3,11,0,5,12,10,0,7,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step89830 : Forces 14 118 13 [1,3,11,0,5,12,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step134348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134350⟩, True.intro⟩, True.intro⟩, step134351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134352 : Forces 14 118 14 [1,3,11,0,5,0,10,12,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134353 : Forces 14 118 14 [1,3,11,13,5,0,10,12,7,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step134354 : Forces 14 118 14 [1,3,11,0,5,13,10,12,7,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step134355 : Forces 14 118 14 [1,3,11,0,5,0,10,12,7,9,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step89831 : Forces 14 118 13 [1,3,11,0,5,0,10,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step134352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134353⟩, True.intro⟩, step134354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89832 : Forces 14 118 13 [1,3,11,0,5,0,10,0,7,9,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51113 : Forces 14 118 12 [1,3,11,0,5,0,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step89828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89829⟩, True.intro⟩, step89830⟩, True.intro⟩, step89831⟩, True.intro⟩, True.intro⟩, step89832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51114 : Forces 14 118 12 [1,3,0,11,5,0,10,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step51115 : Forces 14 118 12 [1,3,0,0,5,11,10,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step51116 : Forces 14 118 12 [1,3,0,0,5,0,10,11,7,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0992628f34518828c2),(1,p 0x1b356a1ab48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step51117 : Forces 14 118 12 [1,3,0,0,5,0,10,0,7,9,11,6,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27616 : Forces 14 118 11 [1,3,0,0,5,0,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step51112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51113⟩, step51114⟩, True.intro⟩, step51115⟩, True.intro⟩, step51116⟩, True.intro⟩, True.intro⟩, step51117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27617 : Forces 14 118 11 [1,3,0,0,5,0,0,10,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682a992628d34518828c2)] ?_
  decide +kernel

theorem step27618 : Forces 14 118 11 [1,3,0,0,5,0,0,0,7,9,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step14453 : Forces 14 118 10 [1,3,0,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step27612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27613⟩, step27614⟩, True.intro⟩, step27615⟩, step27616⟩, step27617⟩, True.intro⟩, True.intro⟩, step27618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27619 : Forces 14 118 11 [1,3,0,0,5,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step27620 : Forces 14 118 11 [1,3,10,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366a9255344731468a41852082902),(2000,p 0x52944cf3463142108),(2000,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step27621 : Forces 14 118 11 [1,3,0,10,5,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27622 : Forces 14 118 11 [1,3,0,0,5,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step51118 : Forces 14 118 12 [1,3,0,0,5,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step51119 : Forces 14 118 12 [1,3,11,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step89833 : Forces 14 118 13 [1,3,0,11,5,0,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89834 : Forces 14 118 13 [1,3,12,11,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89835 : Forces 14 118 13 [1,3,0,11,5,12,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step134356 : Forces 14 118 14 [1,3,0,11,5,0,10,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134357 : Forces 14 118 14 [1,3,13,11,5,0,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134358 : Forces 14 118 14 [1,3,0,11,5,13,10,12,7,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step134359 : Forces 14 118 14 [1,3,0,11,5,0,10,12,7,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step89836 : Forces 14 118 13 [1,3,0,11,5,0,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step134356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134357⟩, True.intro⟩, True.intro⟩, step134358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89837 : Forces 14 118 13 [1,3,0,11,5,0,10,0,7,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step51120 : Forces 14 118 12 [1,3,0,11,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step89833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89834⟩, True.intro⟩, True.intro⟩, step89835⟩, True.intro⟩, step89836⟩, True.intro⟩, step89837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89838 : Forces 14 118 13 [1,3,0,0,5,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89839 : Forces 14 118 13 [1,3,12,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89840 : Forces 14 118 13 [1,3,0,12,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step134360 : Forces 14 118 14 [1,3,0,0,5,11,10,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step134361 : Forces 14 118 14 [1,3,13,0,5,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134362 : Forces 14 118 14 [1,3,0,13,5,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step134363 : Forces 14 118 14 [1,3,0,0,5,11,10,12,7,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step89841 : Forces 14 118 13 [1,3,0,0,5,11,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step134360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134361⟩, step134362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89842 : Forces 14 118 13 [1,3,0,0,5,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step51121 : Forces 14 118 12 [1,3,0,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step89838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89839⟩, step89840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89841⟩, True.intro⟩, step89842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89843 : Forces 14 118 13 [1,3,0,0,5,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89844 : Forces 14 118 13 [1,3,12,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89845 : Forces 14 118 13 [1,3,0,12,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89846 : Forces 14 118 13 [1,3,0,0,5,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89847 : Forces 14 118 13 [1,3,0,0,5,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step51122 : Forces 14 118 12 [1,3,0,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step89843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89844⟩, step89845⟩, True.intro⟩, step89846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51123 : Forces 14 118 12 [1,3,0,0,5,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27623 : Forces 14 118 11 [1,3,0,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step51118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51119⟩, step51120⟩, True.intro⟩, step51121⟩, True.intro⟩, step51122⟩, True.intro⟩, step51123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27624 : Forces 14 118 11 [1,3,0,0,5,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step27625 : Forces 14 118 11 [1,3,0,0,5,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14454 : Forces 14 118 10 [1,3,0,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step27619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27620⟩, step27621⟩, True.intro⟩, step27622⟩, step27623⟩, step27624⟩, True.intro⟩, step27625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14455 : Forces 14 118 10 [1,3,0,0,5,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step14456 : Forces 14 118 10 [1,3,9,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 9996 [(172,p 0xd9ab51b5d54c831478c41862083102),(345,p 0xd9ab51b55544831468a41852082902),(517,p 0xd9ab51755344831468a41852082902),(1552,p 0x2d6b2689e318c),(345,p 0x2689e318c)] ?_
  decide +kernel

theorem step14457 : Forces 14 118 10 [1,3,0,9,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51b5d5448314418834518828c2)] ?_
  decide +kernel

theorem step27626 : Forces 14 118 11 [1,3,0,0,5,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27627 : Forces 14 118 11 [1,3,10,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step27628 : Forces 14 118 11 [1,3,0,10,5,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51124 : Forces 14 118 12 [1,3,0,0,5,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51125 : Forces 14 118 12 [1,3,11,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51126 : Forces 14 118 12 [1,3,0,11,5,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 3334 [(145,p 0x366ad46d72907128308414420834618830c2),(145,p 0x1b356a36b948389418420a34518828c2),(48,p 0x6cd5a8aa6420e1c318818c2),(145,p 0xb5ac4210)] ?_
  decide +kernel

theorem step89848 : Forces 14 118 13 [1,3,0,0,5,9,10,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134364 : Forces 14 118 14 [1,3,12,0,5,9,10,11,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134365 : Forces 14 118 14 [1,3,12,13,5,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134366 : Forces 14 118 14 [1,3,12,0,5,9,10,11,13,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step134367 : Forces 14 118 14 [1,3,12,0,5,9,10,11,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89849 : Forces 14 118 13 [1,3,12,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134366⟩, True.intro⟩, step134367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89850 : Forces 14 118 13 [1,3,0,12,5,9,10,11,0,7,0,6,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d96940a49c4a4c34618830c2),(416,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a501c318818c2)] ?_
  decide +kernel

theorem step89851 : Forces 14 118 13 [1,3,0,0,5,9,10,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89852 : Forces 14 118 13 [1,3,0,0,5,9,10,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step51127 : Forces 14 118 12 [1,3,0,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89849⟩, step89850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89851⟩, True.intro⟩, step89852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89853 : Forces 14 118 13 [1,3,0,0,5,9,10,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134368 : Forces 14 118 14 [1,3,12,0,5,9,10,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134369 : Forces 14 118 14 [1,3,12,13,5,9,10,0,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134370 : Forces 14 118 14 [1,3,12,0,5,9,10,13,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step134371 : Forces 14 118 14 [1,3,12,0,5,9,10,0,11,7,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89854 : Forces 14 118 13 [1,3,12,0,5,9,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step134368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134370⟩, True.intro⟩, True.intro⟩, step134371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89855 : Forces 14 118 13 [1,3,0,12,5,9,10,0,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step134372 : Forces 14 118 14 [1,3,0,0,5,9,10,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step174037 : Forces 14 118 16 [1,3,13,0,5,9,10,12,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step174038 : Forces 14 118 16 [1,3,13,15,5,9,10,12,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step174039 : Forces 14 118 16 [1,3,13,0,5,9,10,12,11,7,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step161373 : Forces 14 118 15 [1,3,13,0,5,9,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134373 : Forces 14 118 14 [1,3,13,0,5,9,10,12,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step161373
  decide +kernel

theorem step134374 : Forces 14 118 14 [1,3,0,13,5,9,10,12,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134375 : Forces 14 118 14 [1,3,0,0,5,9,10,12,11,7,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89856 : Forces 14 118 13 [1,3,0,0,5,9,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step134372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134373⟩, step134374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89857 : Forces 14 118 13 [1,3,0,0,5,9,10,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51128 : Forces 14 118 12 [1,3,0,0,5,9,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89854⟩, step89855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89856⟩, True.intro⟩, True.intro⟩, step89857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51129 : Forces 14 118 12 [1,3,0,0,5,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27629 : Forces 14 118 11 [1,3,0,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51125⟩, step51126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51127⟩, step51128⟩, True.intro⟩, step51129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51130 : Forces 14 118 12 [1,3,0,0,5,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51131 : Forces 14 118 12 [1,3,11,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51132 : Forces 14 118 12 [1,3,0,11,5,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89858 : Forces 14 118 13 [1,3,0,0,5,9,11,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134376 : Forces 14 118 14 [1,3,12,0,5,9,11,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134377 : Forces 14 118 14 [1,3,12,13,5,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134378 : Forces 14 118 14 [1,3,12,0,5,9,11,10,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step134379 : Forces 14 118 14 [1,3,12,0,5,9,11,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89859 : Forces 14 118 13 [1,3,12,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134378⟩, True.intro⟩, step134379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134380 : Forces 14 118 14 [1,3,0,12,5,9,11,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step134381 : Forces 14 118 14 [1,3,13,12,5,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134382 : Forces 14 118 14 [1,3,0,12,5,9,11,10,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step134383 : Forces 14 118 14 [1,3,0,12,5,9,11,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89860 : Forces 14 118 13 [1,3,0,12,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134382⟩, True.intro⟩, step134383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134384 : Forces 14 118 14 [1,3,0,0,5,9,11,10,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step174040 : Forces 14 118 16 [1,3,13,0,5,9,11,10,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step174041 : Forces 14 118 16 [1,3,13,15,5,9,11,10,12,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step174042 : Forces 14 118 16 [1,3,13,0,5,9,11,10,12,7,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161374 : Forces 14 118 15 [1,3,13,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134385 : Forces 14 118 14 [1,3,13,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step161374
  decide +kernel

theorem step134386 : Forces 14 118 14 [1,3,0,13,5,9,11,10,12,7,0,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ab50d5a462d034618830c2),(666,p 0x365ad41c318818c2)] ?_
  decide +kernel

theorem step134387 : Forces 14 118 14 [1,3,0,0,5,9,11,10,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89861 : Forces 14 118 13 [1,3,0,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step134384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134385⟩, step134386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89862 : Forces 14 118 13 [1,3,0,0,5,9,11,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51133 : Forces 14 118 12 [1,3,0,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89859⟩, step89860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89861⟩, True.intro⟩, step89862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89863 : Forces 14 118 13 [1,3,0,0,5,9,0,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step89864 : Forces 14 118 13 [1,3,12,0,5,9,0,10,11,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89865 : Forces 14 118 13 [1,3,0,12,5,9,0,10,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step89866 : Forces 14 118 13 [1,3,0,0,5,9,12,10,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step89867 : Forces 14 118 13 [1,3,0,0,5,9,0,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51134 : Forces 14 118 12 [1,3,0,0,5,9,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89864⟩, step89865⟩, True.intro⟩, True.intro⟩, step89866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89868 : Forces 14 118 13 [1,3,0,0,5,9,0,10,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89869 : Forces 14 118 13 [1,3,12,0,5,9,0,10,0,7,11,6,2] [] Required := by
  refine priced 10002 [(455,p 0x64b4a0990730839468a41852082902),(454,p 0x5ca4a0890730839468a41842082102),(1364,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step89870 : Forces 14 118 13 [1,3,0,12,5,9,0,10,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89871 : Forces 14 118 13 [1,3,0,0,5,9,12,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step89872 : Forces 14 118 13 [1,3,0,0,5,9,0,10,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51135 : Forces 14 118 12 [1,3,0,0,5,9,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step89868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89869⟩, step89870⟩, True.intro⟩, True.intro⟩, step89871⟩, True.intro⟩, step89872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27630 : Forces 14 118 11 [1,3,0,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51131⟩, step51132⟩, True.intro⟩, True.intro⟩, step51133⟩, True.intro⟩, step51134⟩, True.intro⟩, step51135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51136 : Forces 14 118 12 [1,3,0,0,5,9,0,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51137 : Forces 14 118 12 [1,3,11,0,5,9,0,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51138 : Forces 14 118 12 [1,3,0,11,5,9,0,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step89873 : Forces 14 118 13 [1,3,0,0,5,9,11,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134388 : Forces 14 118 14 [1,3,12,0,5,9,11,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134389 : Forces 14 118 14 [1,3,12,13,5,9,11,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step134390 : Forces 14 118 14 [1,3,12,0,5,9,11,13,10,7,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48c5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step134391 : Forces 14 118 14 [1,3,12,0,5,9,11,0,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step89874 : Forces 14 118 13 [1,3,12,0,5,9,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134390⟩, True.intro⟩, True.intro⟩, step134391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89875 : Forces 14 118 13 [1,3,0,12,5,9,11,0,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step134392 : Forces 14 118 14 [1,3,0,0,5,9,11,12,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134393 : Forces 14 118 14 [1,3,13,0,5,9,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step134394 : Forces 14 118 14 [1,3,0,13,5,9,11,12,10,7,0,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ab50d5a462d034618830c2),(666,p 0x365ad41c318818c2)] ?_
  decide +kernel

theorem step134395 : Forces 14 118 14 [1,3,0,0,5,9,11,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step89876 : Forces 14 118 13 [1,3,0,0,5,9,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134393⟩, step134394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89877 : Forces 14 118 13 [1,3,0,0,5,9,11,0,10,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51139 : Forces 14 118 12 [1,3,0,0,5,9,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89874⟩, step89875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89876⟩, True.intro⟩, True.intro⟩, step89877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51140 : Forces 14 118 12 [1,3,0,0,5,9,0,11,10,7,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51141 : Forces 14 118 12 [1,3,0,0,5,9,0,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27631 : Forces 14 118 11 [1,3,0,0,5,9,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step51136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51137⟩, step51138⟩, True.intro⟩, True.intro⟩, step51139⟩, step51140⟩, True.intro⟩, True.intro⟩, step51141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27632 : Forces 14 118 11 [1,3,0,0,5,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14458 : Forces 14 118 10 [1,3,0,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27627⟩, step27628⟩, True.intro⟩, True.intro⟩, step27629⟩, step27630⟩, step27631⟩, True.intro⟩, step27632⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
