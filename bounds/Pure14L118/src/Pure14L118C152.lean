import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6474 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26389 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step48761 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step48762 : Forces 14 118 12 [1,8,10,11,0,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa49529071283111ca40c51852882942),(476,p 0xdb66a9254941c4a0c3c72902946),(238,p 0x6d52949264a0e21061e2948),(239,p 0x1b54a5249928388418314a)] ?_
  decide +kernel

theorem step48763 : Forces 14 118 12 [1,8,10,0,11,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830841478c41852082902),(834,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step48764 : Forces 14 118 12 [1,8,10,0,0,6,7,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step48765 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062278a41842082102)] ?_
  decide +kernel

theorem step48766 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step26390 : Forces 14 118 11 [1,8,10,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48762⟩, step48763⟩, True.intro⟩, True.intro⟩, step48764⟩, True.intro⟩, step48765⟩, step48766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26391 : Forces 14 118 11 [1,8,0,10,0,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 9998 [(345,p 0x6db35492a520e250622394834518820c2),(689,p 0x6db31492a4a0e25061e39482c418820c2),(345,p 0x6d72949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step26392 : Forces 14 118 11 [1,8,0,0,10,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x6db35492a520e250612828f34518828c2),(277,p 0x6db35492a520e250610828f2c418820c2),(278,p 0x1b54a524990838b1c318818c2),(556,p 0x1b54a524890838b1c318818c2)] ?_
  decide +kernel

theorem step26393 : Forces 14 118 11 [1,8,0,0,0,6,7,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26394 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26395 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a9254941c4a0c44f2c418820c2),(357,p 0x366a9254941c4a0c3cd24418820c2),(358,p 0xa52842103491c318818c2),(1428,p 0x842059218c6),(357,p 0x59218c6)] ?_
  decide +kernel

theorem step13664 : Forces 14 118 10 [1,8,0,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26390⟩, step26391⟩, step26392⟩, True.intro⟩, True.intro⟩, step26393⟩, True.intro⟩, step26394⟩, step26395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6475 : Forces 14 118 9 [1,8,0,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13664
  decide +kernel

theorem step6476 : Forces 14 118 9 [1,0,8,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xdb66a9254a41c4a0c4cf1883162882),(1,p 0xdb6629254941c4a0c3cd1483122082),(1,p 0x6d5294926420e34910830e1882)] ?_
  decide +kernel

theorem step6477 : Forces 14 118 9 [1,0,0,8,0,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(92,p 0xdb66a9264a41c520c4c929079a3082),(122,p 0xdb66a9254941c4a0c3c72906922082),(612,p 0xdb6629254941c4a0c3c72906922082),(122,p 0xdb6629254941c4a0c3c72904922082),(367,p 0xdb2529254941c4a0c3c62904922082),(61,p 0x6ad621080a1082)] ?_
  decide +kernel

theorem step6478 : Forces 14 118 9 [1,0,0,0,8,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9264a41c4a0c25051e69a3082),(382,p 0xdb66a925ca41c4a0c25051e6962882),(76,p 0x6db35492a4a0e25061e6962882),(229,p 0x6db35492a4a0e25061a5922082),(153,p 0x6db31492a4a0e25061a5922082),(382,p 0x36a94a49325071648e1882),(76,p 0xdaa529225081248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step6479 : Forces 14 118 9 [1,0,0,0,0,6,7,8,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c89e6962882),(2,p 0x36d94a48a52079a4922082),(2,p 0x6ca52869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6480 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,8,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0xd9ab50d5a4b94838941889e6962882),(139,p 0xd9ab50d5a4a9483894187964922082),(139,p 0x6ad64c841c69238e1882)] ?_
  decide +kernel

theorem step6481 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,0,8,2,3] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step2890 : Forces 14 118 8 [1,0,0,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step6474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6475⟩, step6476⟩, step6477⟩, step6478⟩, True.intro⟩, True.intro⟩, step6479⟩, True.intro⟩, step6480⟩, step6481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2891 : Forces 14 118 8 [1,0,0,0,0,6,0,7,4,0,0,2,3] [] Required := by
  refine priced 10001 [(499,p 0x1b6cd5246a9054a3989a269a3082),(78,p 0x1b6cd5245a904c939879a5922082),(210,p 0x1b6ca52452904c939879a4922082),(473,p 0xdaa529244739869248e1882),(26,p 0x36529444739869238e1882),(236,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2892 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b54a39899e6962882),(578,p 0x1b356a1ab49754939889e6962882),(144,p 0x1b356a1ab49754939889a6962882),(116,p 0x1b356a1ab4954c83987964922082),(29,p 0x4cf1ce61238e1882),(433,p 0x739c38a1082)] ?_
  decide +kernel

theorem step2893 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994c939899e6962882),(790,p 0xd9aa4954c939879a5922082),(1579,p 0x44739c59238a1082)] ?_
  decide +kernel

theorem step2894 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13665 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step26396 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step26397 : Forces 14 118 11 [1,7,9,10,0,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step48767 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48768 : Forces 14 118 12 [1,7,9,11,10,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(351,p 0x1b6cd524a94839320c50e620630c3184),(175,p 0xdb66a9254a41c98e62873103186),(176,p 0x6db35492a520e4c73143188),(175,p 0x6db35492a4a0e4c73143188),(702,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step48769 : Forces 14 118 12 [1,7,9,0,10,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48770 : Forces 14 118 12 [1,7,9,0,10,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step48771 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step48772 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26398 : Forces 14 118 11 [1,7,9,0,10,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48768⟩, True.intro⟩, step48769⟩, True.intro⟩, step48770⟩, True.intro⟩, step48771⟩, step48772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26399 : Forces 14 118 11 [1,7,9,0,0,10,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step26400 : Forces 14 118 11 [1,7,9,0,0,0,6,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step26401 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step26402 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c99e68a41842082102),(1539,p 0xa94a49321071e6962106)] ?_
  decide +kernel

theorem step13666 : Forces 14 118 10 [1,7,9,0,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26397⟩, step26398⟩, step26399⟩, True.intro⟩, step26400⟩, True.intro⟩, step26401⟩, step26402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26403 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26404 : Forces 14 118 11 [1,7,10,9,0,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step26405 : Forces 14 118 11 [1,7,0,9,10,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0x6db35492e520e4c9314398834518828c2),(348,p 0x6db35492e520e4c8314398834518828c2),(349,p 0x6db35492a4a0e4c831439882c518828c2),(233,p 0x36a94a49325071e318a24318818c2),(116,p 0x356b12840631818c6)] ?_
  decide +kernel

theorem step48773 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48774 : Forces 14 118 12 [1,7,11,9,0,10,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step48775 : Forces 14 118 12 [1,7,0,9,11,10,6,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48776 : Forces 14 118 12 [1,7,0,9,0,10,6,11,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e294626394834518828c2),(1111,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48777 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step48778 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step26406 : Forces 14 118 11 [1,7,0,9,0,10,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48774⟩, True.intro⟩, step48775⟩, True.intro⟩, True.intro⟩, step48776⟩, True.intro⟩, step48777⟩, step48778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26407 : Forces 14 118 11 [1,7,0,9,0,0,6,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51caa6394834518828c2),(1111,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step26408 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step26409 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(476,p 0x366a9254a41c9a239482c518828c2),(476,p 0x366a9254941c99e39482c418820c2),(477,p 0x2a52924c941c79a294824318818c2),(476,p 0x421034529418c6)] ?_
  decide +kernel

theorem step13667 : Forces 14 118 10 [1,7,0,9,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26404⟩, True.intro⟩, step26405⟩, step26406⟩, True.intro⟩, step26407⟩, True.intro⟩, step26408⟩, step26409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26410 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48779 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48780 : Forces 14 118 12 [1,7,10,11,9,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(351,p 0x1b6cd524a94839320c50e620630c3184),(175,p 0xdb66a9254a41c98e62873103186),(176,p 0x6db35492a520e4c73143188),(175,p 0x6db35492a4a0e4c73143188),(702,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step48781 : Forces 14 118 12 [1,7,10,0,9,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48782 : Forces 14 118 12 [1,7,10,0,9,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step48783 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step86848 : Forces 14 118 13 [1,7,10,0,9,0,6,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step86849 : Forces 14 118 13 [1,7,10,12,9,0,6,0,4,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step86850 : Forces 14 118 13 [1,7,10,0,9,12,6,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step86851 : Forces 14 118 13 [1,7,10,0,9,0,6,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86852 : Forces 14 118 13 [1,7,10,0,9,0,6,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48784 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86849⟩, True.intro⟩, step86850⟩, True.intro⟩, step86851⟩, True.intro⟩, step86852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26411 : Forces 14 118 11 [1,7,10,0,9,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48780⟩, True.intro⟩, step48781⟩, True.intro⟩, step48782⟩, True.intro⟩, step48783⟩, step48784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26412 : Forces 14 118 11 [1,7,0,10,9,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0x6db35492e520e4c9314398834518828c2),(348,p 0x6db35492e520e4c8314398834518828c2),(349,p 0x6db35492a4a0e4c831439882c518828c2),(233,p 0x36a94a49325071e318a24318818c2),(116,p 0x356b12840631818c6)] ?_
  decide +kernel

theorem step26413 : Forces 14 118 11 [1,7,0,0,9,10,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(755,p 0x6db35492a520e250612828f34518828c2),(188,p 0x36d9aa495250712830d2c418820c2),(378,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step26414 : Forces 14 118 11 [1,7,0,0,9,0,6,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(370,p 0x6db35491aa40a51c992628f34518828c2),(371,p 0x6db354914a40a51c992628f2c518828c2),(740,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step26415 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step48785 : Forces 14 118 12 [1,7,0,0,9,0,6,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132860 : Forces 14 118 14 [1,7,11,0,9,0,6,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132861 : Forces 14 118 14 [1,7,11,13,9,0,6,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c73143188),(1539,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step132862 : Forces 14 118 14 [1,7,11,0,9,13,6,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step132863 : Forces 14 118 14 [1,7,11,0,9,0,6,13,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step132864 : Forces 14 118 14 [1,7,11,0,9,0,6,0,4,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step86853 : Forces 14 118 13 [1,7,11,0,9,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132861⟩, True.intro⟩, step132862⟩, True.intro⟩, step132863⟩, True.intro⟩, step132864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48786 : Forces 14 118 12 [1,7,11,0,9,0,6,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86853
  decide +kernel

theorem step48787 : Forces 14 118 12 [1,7,0,11,9,0,6,0,4,0,10,2,3] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c831439882c518828c2),(455,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step132865 : Forces 14 118 14 [1,7,0,0,9,11,6,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132866 : Forces 14 118 14 [1,7,13,0,9,11,6,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step132867 : Forces 14 118 14 [1,7,0,13,9,11,6,0,4,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step132868 : Forces 14 118 14 [1,7,0,0,9,11,6,13,4,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132869 : Forces 14 118 14 [1,7,0,0,9,11,6,0,4,13,10,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step86854 : Forces 14 118 13 [1,7,0,0,9,11,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132866⟩, step132867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132868⟩, True.intro⟩, step132869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48788 : Forces 14 118 12 [1,7,0,0,9,11,6,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86854
  decide +kernel

theorem step48789 : Forces 14 118 12 [1,7,0,0,9,0,6,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48790 : Forces 14 118 12 [1,7,0,0,9,0,6,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26416 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48786⟩, step48787⟩, True.intro⟩, step48788⟩, True.intro⟩, step48789⟩, True.intro⟩, step48790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13668 : Forces 14 118 10 [1,7,0,0,9,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26411⟩, step26412⟩, True.intro⟩, step26413⟩, True.intro⟩, step26414⟩, True.intro⟩, step26415⟩, step26416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26417 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step48791 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step86855 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86856 : Forces 14 118 13 [1,7,10,11,12,9,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86857 : Forces 14 118 13 [1,7,10,11,0,9,6,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step86858 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab49529071283111ca40e51852882942),(833,p 0x6cd5a86ad254a41c4a0c4472902946)] ?_
  decide +kernel

theorem step86859 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48792 : Forces 14 118 12 [1,7,10,11,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86856⟩, True.intro⟩, True.intro⟩, step86857⟩, True.intro⟩, step86858⟩, step86859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86860 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86861 : Forces 14 118 13 [1,7,10,12,11,9,6,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(133,p 0x1b6cd524a94838a4184a0a),(400,p 0x1b6cd524a948389418420a),(134,p 0xdb66a9254941c4a0c),(666,p 0xdb652924c941c4a0c)] ?_
  decide +kernel

theorem step86862 : Forces 14 118 13 [1,7,10,0,11,9,6,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step86863 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab495290712830841478e41852082902),(833,p 0x1b356a1ab495290712830841478a41842082102)] ?_
  decide +kernel

theorem step86864 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48793 : Forces 14 118 12 [1,7,10,0,11,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86862⟩, True.intro⟩, step86863⟩, step86864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48794 : Forces 14 118 12 [1,7,10,0,0,9,6,11,4,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step48795 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step48796 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e25061e68a41842082102),(1,p 0x529421081a2108),(2,p 0x2108162108)] ?_
  decide +kernel

theorem step26418 : Forces 14 118 11 [1,7,10,0,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48792⟩, step48793⟩, True.intro⟩, True.intro⟩, step48794⟩, True.intro⟩, step48795⟩, step48796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48797 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86865 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86866 : Forces 14 118 13 [1,7,11,10,12,9,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86867 : Forces 14 118 13 [1,7,11,10,0,9,6,12,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step86868 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab49529071283111ca40e51852882942),(833,p 0x6cd5a86ad254a41c4a0c4472902946)] ?_
  decide +kernel

theorem step86869 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,0,12,2,3] [] Required := by
  refine priced 10000 [(364,p 0xd9aa49529071283111ca40c51852882942),(545,p 0x366a9254941c4a0c3c72902946),(727,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step48798 : Forces 14 118 12 [1,7,11,10,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86866⟩, True.intro⟩, True.intro⟩, step86867⟩, True.intro⟩, step86868⟩, step86869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48799 : Forces 14 118 12 [1,7,0,10,11,9,6,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48800 : Forces 14 118 12 [1,7,0,10,0,9,6,11,4,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step48801 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step48802 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step26419 : Forces 14 118 11 [1,7,0,10,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48798⟩, True.intro⟩, step48799⟩, True.intro⟩, True.intro⟩, step48800⟩, True.intro⟩, step48801⟩, step48802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26420 : Forces 14 118 11 [1,7,0,0,10,9,6,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(645,p 0x6db35492a520e250612828f34518828c2),(323,p 0x6db35492a4a0e250610828f2c418820c2),(322,p 0x1b54a52499083891c318818c2),(323,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step26421 : Forces 14 118 11 [1,7,0,0,0,9,6,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26422 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26423 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step13669 : Forces 14 118 10 [1,7,0,0,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26418⟩, step26419⟩, step26420⟩, True.intro⟩, True.intro⟩, step26421⟩, True.intro⟩, step26422⟩, step26423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13670 : Forces 14 118 10 [1,7,0,0,0,0,6,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(144,p 0xdb66a9235481aa3954d134518828c2),(360,p 0xdb66a92314814a3954cf34518828c2),(72,p 0xdb66a92294814a39344f2c518828c2),(1007,p 0x36a94a48f34b24318818c2),(72,p 0x36a94a48f2c924318818c2)] ?_
  decide +kernel

theorem step13671 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13672 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a9283933cd2c418820c2),(2,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step6482 : Forces 14 118 9 [1,7,0,0,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13666⟩, step13667⟩, step13668⟩, step13669⟩, True.intro⟩, step13670⟩, True.intro⟩, step13671⟩, step13672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2895 : Forces 14 118 8 [1,7,0,0,0,0,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6482
  decide +kernel

theorem step2896 : Forces 14 118 8 [1,0,7,0,0,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6cd524a94839344f1483162882),(834,p 0x1b54a524990838f34910830e1882)] ?_
  decide +kernel

theorem step2897 : Forces 14 118 8 [1,0,0,7,0,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd524b9483934472906962882),(476,p 0x1b6cc524a9283933c72905922082),(477,p 0x1b54a524992838f34529048e1882)] ?_
  decide +kernel

theorem step2898 : Forces 14 118 8 [1,0,0,0,7,0,6,0,4,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x1b6cd524a94839320c51e5962882),(385,p 0x1b64a524992838f1cc51648e1882),(384,p 0x1b54a524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step2899 : Forces 14 118 8 [1,0,0,0,0,7,6,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd524a94838941899e6962882),(476,p 0x1b6cd524a92838941879e5922082),(477,p 0xdaa52924c941c69248e1882)] ?_
  decide +kernel

theorem step2900 : Forces 14 118 8 [1,0,0,0,0,0,6,7,4,0,0,2,3] [] Required := by
  refine priced 10001 [(41,p 0x1b6cd5246a90354736baa9a64882),(163,p 0x1b6cd5246a9035472a9a26962882),(245,p 0x1b6cd5245a9029472689e6962882),(163,p 0x1b6cd5245a9029472689e5962882),(898,p 0x6d529492259648e1882)] ?_
  decide +kernel

theorem step2901 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b29072a99e6962882),(578,p 0x1b356a1ab49729072689e6962882),(144,p 0x1b356a1ab49729072689a6962882),(116,p 0x1b356a1ab4952507227964922082),(29,p 0x4a101cc61238e1882),(433,p 0x631838a1082)] ?_
  decide +kernel

theorem step2902 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa49925072699e6962882),(790,p 0xd9aa49525072679a5922082),(1579,p 0x21081a59238a1082)] ?_
  decide +kernel

theorem step1436 : Forces 14 118 7 [1,0,0,0,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step2894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2895⟩, step2896⟩, step2897⟩, step2898⟩, step2899⟩, True.intro⟩, step2900⟩, True.intro⟩, step2901⟩, step2902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1437 : Forces 14 118 7 [1,0,0,0,0,0,0,6,4,0,0,2,3] [] Required := by
  refine priced 10005 [(27,p 0x36d9aa48d520aa69a269a3082),(651,p 0x36d9aa48d520aa699e6962882),(243,p 0x36a94a48a5209a26964922082),(190,p 0x1b54a5249a269648e1882),(81,p 0x6ca52889e69648e1882),(28,p 0xd5ac79a69648e1882),(81,p 0xd5ac79a69238e1882),(271,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step1438 : Forces 14 118 7 [1,0,0,0,0,0,0,0,4,6,0,2,3] [] Required := by
  refine priced 10000 [(120,p 0x366ad435692eaaa89e6962882),(723,p 0x366ad435692eaa689e6962882),(121,p 0x366ad435692eaa67964922082),(120,p 0x356b2689e69238e1882),(61,p 0x3c731838a1082),(843,p 0xa1082)] ?_
  decide +kernel

theorem step1439 : Forces 14 118 7 [1,0,0,0,0,0,0,0,4,0,6,2,3] [] Required := by
  refine priced 10001 [(111,p 0x1b354932aa689e6962882),(167,p 0x1b35492eaa689e6962882),(111,p 0x1b35492e9a679a5922082),(500,p 0x1b3549269a679a5922082),(111,p 0x1b3549269a669a4922082),(278,p 0x1729492699e69648e1882),(278,p 0x2679a69238a1082),(888,p 0x2279a59238a1082)] ?_
  decide +kernel

theorem step1440 : Forces 14 118 7 [1,0,0,0,0,0,0,0,0,4,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6cd5a8daeaa689e6962882),(2,p 0x6cd5a8aaa9a279a4922082),(2,p 0xd5ac9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6483 : Forces 14 118 9 [1,6,0,0,0,0,0,0,0,4,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
