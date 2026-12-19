import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step776 : Forces 13 101 5 [1,0,0,0,0,0,0,0,2,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6593149329a689e5962882),(1,p 0x6593149269a279a4922082),(1,p 0x19314a2689e69638e1882)] ?_
  decide +kernel

theorem step6100 : Forces 13 101 7 [1,4,0,0,0,0,0,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step13065 : Forces 13 101 8 [1,4,6,0,0,0,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a278a41852082902),(1,p 0x1964c5249a689e68841842082102),(1,p 0x64c5289a279a2908)] ?_
  decide +kernel

theorem step13066 : Forces 13 101 8 [1,4,6,7,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 10002 [(1039,p 0xcb262925534cf18a40a51852882942),(130,p 0x1964c524aa689e3148),(130,p 0x1964c5249a689e3148),(130,p 0x65931492699e294a),(129,p 0x19294a2699e294a),(130,p 0x19294a2679a294a)] ?_
  decide +kernel

theorem step28550 : Forces 13 101 9 [1,4,6,0,7,0,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step28551 : Forces 13 101 9 [1,4,6,8,7,0,0,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step28552 : Forces 13 101 9 [1,4,6,0,7,8,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(769,p 0x65931492a992730739468c41852082902),(2308,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step61006 : Forces 13 101 10 [1,4,6,0,7,0,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61007 : Forces 13 101 10 [1,4,6,9,7,0,8,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61008 : Forces 13 101 10 [1,4,6,0,7,9,8,0,2,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step61009 : Forces 13 101 10 [1,4,6,0,7,0,8,9,2,0,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step61010 : Forces 13 101 10 [1,4,6,0,7,0,8,0,2,9,0,3] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step61011 : Forces 13 101 10 [1,4,6,0,7,0,8,0,2,0,9,3] [] Required := by
  refine priced 10000 [(769,p 0x1931492a4a0e4c731468a41852082902),(513,p 0x1931492a4a0e3c731458a41842082102),(1026,p 0x14a509420318c),(1538,p 0x318c)] ?_
  decide +kernel

theorem step28553 : Forces 13 101 9 [1,4,6,0,7,0,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61007⟩, True.intro⟩, step61008⟩, True.intro⟩, step61009⟩, True.intro⟩, step61010⟩, step61011⟩, True.intro⟩
  decide +kernel

theorem step28554 : Forces 13 101 9 [1,4,6,0,7,0,0,8,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step28555 : Forces 13 101 9 [1,4,6,0,7,0,0,0,2,8,0,3] [] Required := by
  refine collision 1 3 8 10 10 ?_
  decide +kernel

theorem step28556 : Forces 13 101 9 [1,4,6,0,7,0,0,0,2,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step13067 : Forces 13 101 8 [1,4,6,0,7,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28551⟩, True.intro⟩, step28552⟩, step28553⟩, step28554⟩, True.intro⟩, step28555⟩, step28556⟩, True.intro⟩
  decide +kernel

theorem step13068 : Forces 13 101 8 [1,4,6,0,0,7,0,0,2,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step28557 : Forces 13 101 9 [1,4,6,0,0,0,7,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step28558 : Forces 13 101 9 [1,4,6,8,0,0,7,0,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step61012 : Forces 13 101 10 [1,4,6,0,8,0,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61013 : Forces 13 101 10 [1,4,6,9,8,0,7,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61014 : Forces 13 101 10 [1,4,6,0,8,9,7,0,2,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step61015 : Forces 13 101 10 [1,4,6,0,8,0,7,9,2,0,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step61016 : Forces 13 101 10 [1,4,6,0,8,0,7,0,2,9,0,3] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step61017 : Forces 13 101 10 [1,4,6,0,8,0,7,0,2,0,9,3] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e4c731468a41852082902),(953,p 0x1931492a4a0e44731458a41842082102),(952,p 0x8420318c),(952,p 0x318c)] ?_
  decide +kernel

theorem step28559 : Forces 13 101 9 [1,4,6,0,8,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61013⟩, True.intro⟩, step61014⟩, True.intro⟩, step61015⟩, True.intro⟩, step61016⟩, step61017⟩, True.intro⟩
  decide +kernel

theorem step28560 : Forces 13 101 9 [1,4,6,0,0,8,7,0,2,0,0,3] [] Required := by
  refine priced 10000 [(312,p 0x65931492a4a0e25061e68a41852082902),(938,p 0x65931492a4a0e25061e68a41842082102),(625,p 0xcaa529225081a2108),(625,p 0xc5ac294a)] ?_
  decide +kernel

theorem step28561 : Forces 13 101 9 [1,4,6,0,0,0,7,8,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step28562 : Forces 13 101 9 [1,4,6,0,0,0,7,0,2,8,0,3] [] Required := by
  refine collision 1 3 8 10 10 ?_
  decide +kernel

theorem step28563 : Forces 13 101 9 [1,4,6,0,0,0,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step13069 : Forces 13 101 8 [1,4,6,0,0,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28558⟩, step28559⟩, step28560⟩, True.intro⟩, step28561⟩, True.intro⟩, step28562⟩, step28563⟩, True.intro⟩
  decide +kernel

theorem step13070 : Forces 13 101 8 [1,4,6,0,0,0,0,7,2,0,0,3] [] Required := by
  refine priced 10000 [(233,p 0xcb2629231482a9a668c41852082902),(465,p 0xcb2629231482a9a268c41852082902),(232,p 0xcb2629231482a9a268a41842082102),(698,p 0x64a52889a5922106)] ?_
  decide +kernel

theorem step13071 : Forces 13 101 8 [1,4,6,0,0,0,0,0,2,7,0,3] [] Required := by
  refine priced 9998 [(92,p 0xc98b50c5a4caa9a278c41852082902),(183,p 0xc98b50c5a4caa9a278a41852082902),(275,p 0xc98b50c5a4caa99e68a41852082902),(92,p 0xc98b50c5a4caa79e68a41852082902),(275,p 0xc98b50c5a4aaa79e58a41842082102),(367,p 0xc98b50c5a4aa679e58a41842082102),(1010,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step13072 : Forces 13 101 8 [1,4,6,0,0,0,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step6101 : Forces 13 101 7 [1,4,6,0,0,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13066⟩, step13067⟩, step13068⟩, step13069⟩, step13070⟩, True.intro⟩, step13071⟩, step13072⟩, True.intro⟩
  decide +kernel

theorem step13073 : Forces 13 101 8 [1,4,0,6,0,0,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step13074 : Forces 13 101 8 [1,4,7,6,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 10002 [(1039,p 0xcb262925534cf18a40a51852882942),(130,p 0x1964c524aa689e3148),(130,p 0x1964c5249a689e3148),(130,p 0x65931492699e294a),(129,p 0x19294a2699e294a),(130,p 0x19294a2679a294a)] ?_
  decide +kernel

theorem step13075 : Forces 13 101 8 [1,4,0,6,7,0,0,0,2,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0xcb262926554c9314398834618830c2),(541,p 0xcb262926554c731439882c518828c2),(270,p 0xcb262925533c731439882c418820c2),(541,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step13076 : Forces 13 101 8 [1,4,0,6,0,7,0,0,2,0,0,3] [] Required := by
  refine priced 17 [(1,p 0xcb2629265524e61e394834518828c2),(1,p 0xcb2629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step13077 : Forces 13 101 8 [1,4,0,6,0,0,7,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step13078 : Forces 13 101 8 [1,4,0,6,0,0,0,7,2,0,0,3] [] Required := by
  refine priced 10001 [(26,p 0xcb26292314832aa6494844618830c2),(775,p 0xcb2629231482a9a2394834518828c2),(181,p 0xcb2629231482a99a31482c418820c2),(103,p 0x64a5289a2294a24418820c2)] ?_
  decide +kernel

theorem step13079 : Forces 13 101 8 [1,4,0,6,0,0,0,0,2,7,0,3] [] Required := by
  refine priced 40 [(1,p 0xc98b50c5a4caa9a239482c518828c2),(1,p 0xc98b50c5a4ca699e39482c418820c2),(4,p 0xc98b50c5a4aa679e314824418820c2)] ?_
  decide +kernel

theorem step28564 : Forces 13 101 9 [1,4,0,6,0,0,0,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step28565 : Forces 13 101 9 [1,4,8,6,0,0,0,0,2,0,7,3] [] Required := by
  refine priced 10001 [(154,p 0x3262926534cf18a40a51852882942),(769,p 0x3262925534cf18a40a51852882942),(308,p 0x64c5249a689e3148),(154,p 0x64c5249a689a3148),(230,p 0x54a5249a67962948)] ?_
  decide +kernel

theorem step61018 : Forces 13 101 10 [1,4,0,6,8,0,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step61019 : Forces 13 101 10 [1,4,9,6,8,0,0,0,2,0,7,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step181577 : Forces 13 101 12 [1,4,0,6,8,9,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181578 : Forces 13 101 12 [1,4,11,6,8,9,0,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step269429 : Forces 13 101 13 [1,4,0,6,8,9,11,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269430 : Forces 13 101 13 [1,4,12,6,8,9,11,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269431 : Forces 13 101 13 [1,4,0,6,8,9,11,12,2,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step269432 : Forces 13 101 13 [1,4,0,6,8,9,11,0,2,12,7,3] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step181579 : Forces 13 101 12 [1,4,0,6,8,9,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269431⟩, True.intro⟩, step269432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181580 : Forces 13 101 12 [1,4,0,6,8,9,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181581 : Forces 13 101 12 [1,4,0,6,8,9,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113741 : Forces 13 101 11 [1,4,0,6,8,9,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181579⟩, step181580⟩, True.intro⟩, step181581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61020 : Forces 13 101 10 [1,4,0,6,8,9,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113741
  decide +kernel

theorem step61021 : Forces 13 101 10 [1,4,0,6,8,0,9,0,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0x19314932520e4c731439882c518828c2),(370,p 0x1931492a4a0e4c731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step61022 : Forces 13 101 10 [1,4,0,6,8,0,0,9,2,0,7,3] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4154c8314398834518828c2),(264,p 0x19314916a4134c631431882c418820c2),(263,p 0x44631818c6)] ?_
  decide +kernel

theorem step61023 : Forces 13 101 10 [1,4,0,6,8,0,0,0,2,9,7,3] [] Required := by
  refine priced 10003 [(455,p 0x6554c731439882c518828c2),(909,p 0x5533c7314318824418820c2),(454,p 0x4cf3c631418c6),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step28566 : Forces 13 101 9 [1,4,0,6,8,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61019⟩, True.intro⟩, True.intro⟩, step61020⟩, step61021⟩, step61022⟩, True.intro⟩, step61023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61024 : Forces 13 101 10 [1,4,0,6,0,8,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61025 : Forces 13 101 10 [1,4,9,6,0,8,0,0,2,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x1931492e992730f18a40a51852882942)] ?_
  decide +kernel

theorem step181582 : Forces 13 101 12 [1,4,0,6,9,8,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181583 : Forces 13 101 12 [1,4,11,6,9,8,0,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step269433 : Forces 13 101 13 [1,4,0,6,9,8,11,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269434 : Forces 13 101 13 [1,4,12,6,9,8,11,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269435 : Forces 13 101 13 [1,4,0,6,9,8,11,12,2,0,7,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step269436 : Forces 13 101 13 [1,4,0,6,9,8,11,0,2,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step181584 : Forces 13 101 12 [1,4,0,6,9,8,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269435⟩, True.intro⟩, step269436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181585 : Forces 13 101 12 [1,4,0,6,9,8,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181586 : Forces 13 101 12 [1,4,0,6,9,8,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113742 : Forces 13 101 11 [1,4,0,6,9,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181584⟩, step181585⟩, True.intro⟩, step181586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61026 : Forces 13 101 10 [1,4,0,6,9,8,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113742
  decide +kernel

theorem step61027 : Forces 13 101 10 [1,4,0,6,0,8,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61028 : Forces 13 101 10 [1,4,0,6,0,8,0,9,2,0,7,3] [] Required := by
  refine priced 50 [(2,p 0x19314918a41524e626394834518828c2),(1,p 0x19314918a41324e61e31482c518828c2),(3,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step61029 : Forces 13 101 10 [1,4,0,6,0,8,0,0,2,9,7,3] [] Required := by
  refine priced 9998 [(256,p 0x65524e61e39482c418820c2),(1282,p 0x5531ce61e314824418820c2),(513,p 0x99e39cc34529018c6),(257,p 0x739c294a)] ?_
  decide +kernel

theorem step28567 : Forces 13 101 9 [1,4,0,6,0,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61025⟩, True.intro⟩, step61026⟩, True.intro⟩, step61027⟩, step61028⟩, True.intro⟩, step61029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61030 : Forces 13 101 10 [1,4,0,6,0,0,8,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61031 : Forces 13 101 10 [1,4,9,6,0,0,8,0,2,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x1931492e4a0e4cf18a40a51852882942)] ?_
  decide +kernel

theorem step61032 : Forces 13 101 10 [1,4,0,6,9,0,8,0,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0x19314932520e4c731439882c518828c2),(370,p 0x1931492a4a0e4c731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step61033 : Forces 13 101 10 [1,4,0,6,0,9,8,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61034 : Forces 13 101 10 [1,4,0,6,0,0,8,9,2,0,7,3] [] Required := by
  refine priced 9999 [(278,p 0x19314918a40a51c9a239482c518828c2),(278,p 0x19314918a40a51c99e39482c518828c2),(277,p 0xc98a48c52099e39482c518828c2),(278,p 0xc98a48a52099e31482c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step61035 : Forces 13 101 10 [1,4,0,6,0,0,8,0,2,9,7,3] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step28568 : Forces 13 101 9 [1,4,0,6,0,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61031⟩, True.intro⟩, step61032⟩, step61033⟩, True.intro⟩, step61034⟩, True.intro⟩, step61035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28569 : Forces 13 101 9 [1,4,0,6,0,0,0,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28570 : Forces 13 101 9 [1,4,0,6,0,0,0,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13080 : Forces 13 101 8 [1,4,0,6,0,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28565⟩, True.intro⟩, step28566⟩, step28567⟩, step28568⟩, step28569⟩, True.intro⟩, step28570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6102 : Forces 13 101 7 [1,4,0,6,0,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13074⟩, True.intro⟩, step13075⟩, step13076⟩, step13077⟩, step13078⟩, True.intro⟩, step13079⟩, step13080⟩, True.intro⟩
  decide +kernel

theorem step13081 : Forces 13 101 8 [1,4,0,0,6,0,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28571 : Forces 13 101 9 [1,4,7,0,6,0,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step28572 : Forces 13 101 9 [1,4,7,8,6,0,0,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step28573 : Forces 13 101 9 [1,4,7,0,6,8,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(769,p 0x65931492a992730739468c41852082902),(2308,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step61036 : Forces 13 101 10 [1,4,7,0,6,0,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61037 : Forces 13 101 10 [1,4,7,9,6,0,8,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61038 : Forces 13 101 10 [1,4,7,0,6,9,8,0,2,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step61039 : Forces 13 101 10 [1,4,7,0,6,0,8,9,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step61040 : Forces 13 101 10 [1,4,7,0,6,0,8,0,2,9,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61041 : Forces 13 101 10 [1,4,7,0,6,0,8,0,2,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28574 : Forces 13 101 9 [1,4,7,0,6,0,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61037⟩, True.intro⟩, step61038⟩, True.intro⟩, step61039⟩, True.intro⟩, step61040⟩, step61041⟩, True.intro⟩
  decide +kernel

theorem step28575 : Forces 13 101 9 [1,4,7,0,6,0,0,8,2,0,0,3] [] Required := by
  refine priced 20 [(2,p 0x659314918a4154c831468c41852082902),(1,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step28576 : Forces 13 101 9 [1,4,7,0,6,0,0,0,2,8,0,3] [] Required := by
  refine priced 10000 [(313,p 0x64c5a862d25d54c731468c41852082902),(156,p 0x64c5a862d25554c731468c41852082902),(312,p 0x64c5a862d25533c731468a41852082902),(625,p 0x19316a18b4954cf1cc5162106),(625,p 0x62d64cf3c63142108),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step28577 : Forces 13 101 9 [1,4,7,0,6,0,0,0,2,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13082 : Forces 13 101 8 [1,4,7,0,6,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28572⟩, True.intro⟩, step28573⟩, step28574⟩, step28575⟩, True.intro⟩, step28576⟩, step28577⟩, True.intro⟩
  decide +kernel

theorem step13083 : Forces 13 101 8 [1,4,0,7,6,0,0,0,2,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0xcb262926554c9314398834618830c2),(541,p 0xcb262926554c731439882c518828c2),(270,p 0xcb262925533c731439882c418820c2),(541,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step28578 : Forces 13 101 9 [1,4,0,0,6,7,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28579 : Forces 13 101 9 [1,4,8,0,6,7,0,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step28580 : Forces 13 101 9 [1,4,0,8,6,7,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730939439c834618830c2),(834,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step61042 : Forces 13 101 10 [1,4,0,0,6,7,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61043 : Forces 13 101 10 [1,4,9,0,6,7,8,0,2,0,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61044 : Forces 13 101 10 [1,4,0,9,6,7,8,0,2,0,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61045 : Forces 13 101 10 [1,4,0,0,6,7,8,9,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step61046 : Forces 13 101 10 [1,4,0,0,6,7,8,0,2,9,0,3] [] Required := by
  refine priced 10000 [(500,p 0x3262d4316932520e290612828f3c618830c2),(333,p 0xc98b50c5a4a92838d24318818c2),(167,p 0xc98b50c5a4990838d24318818c2),(333,p 0xc98b50c5a4990838b1c318818c2),(167,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step113743 : Forces 13 101 11 [1,4,0,0,6,7,8,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113744 : Forces 13 101 11 [1,4,10,0,6,7,8,0,2,0,9,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113745 : Forces 13 101 11 [1,4,0,10,6,7,8,0,2,0,9,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113746 : Forces 13 101 11 [1,4,0,0,6,7,8,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113747 : Forces 13 101 11 [1,4,0,0,6,7,8,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61047 : Forces 13 101 10 [1,4,0,0,6,7,8,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113744⟩, step113745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113746⟩, True.intro⟩, step113747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28581 : Forces 13 101 9 [1,4,0,0,6,7,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61043⟩, step61044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61045⟩, True.intro⟩, step61046⟩, step61047⟩, True.intro⟩
  decide +kernel

theorem step28582 : Forces 13 101 9 [1,4,0,0,6,7,0,8,2,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step28583 : Forces 13 101 9 [1,4,0,0,6,7,0,0,2,8,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step61048 : Forces 13 101 10 [1,4,0,0,6,7,0,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61049 : Forces 13 101 10 [1,4,9,0,6,7,0,0,2,0,8,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61050 : Forces 13 101 10 [1,4,0,9,6,7,0,0,2,0,8,3] [] Required := by
  refine priced 9998 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0x54a52439ce)] ?_
  decide +kernel

theorem step113748 : Forces 13 101 11 [1,4,0,0,6,7,9,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269437 : Forces 13 101 13 [1,4,10,0,6,7,9,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269438 : Forces 13 101 13 [1,4,10,12,6,7,9,0,2,0,8,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step269439 : Forces 13 101 13 [1,4,10,0,6,7,9,12,2,0,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269440 : Forces 13 101 13 [1,4,10,0,6,7,9,0,2,12,8,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step181587 : Forces 13 101 12 [1,4,10,0,6,7,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269439⟩, True.intro⟩, step269440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113749 : Forces 13 101 11 [1,4,10,0,6,7,9,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181587
  decide +kernel

theorem step113750 : Forces 13 101 11 [1,4,0,10,6,7,9,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113751 : Forces 13 101 11 [1,4,0,0,6,7,9,10,2,0,8,3] [] Required := by
  refine priced 41 [(1,p 0x64c5246290314714a30f2c518828c2),(3,p 0x19314918a40f2c518828c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step113752 : Forces 13 101 11 [1,4,0,0,6,7,9,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61051 : Forces 13 101 10 [1,4,0,0,6,7,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113749⟩, step113750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113751⟩, True.intro⟩, step113752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61052 : Forces 13 101 10 [1,4,0,0,6,7,0,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61053 : Forces 13 101 10 [1,4,0,0,6,7,0,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28584 : Forces 13 101 9 [1,4,0,0,6,7,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61049⟩, step61050⟩, True.intro⟩, True.intro⟩, step61051⟩, step61052⟩, True.intro⟩, step61053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13084 : Forces 13 101 8 [1,4,0,0,6,7,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28579⟩, step28580⟩, True.intro⟩, True.intro⟩, step28581⟩, step28582⟩, True.intro⟩, step28583⟩, step28584⟩, True.intro⟩
  decide +kernel

end Pure13L101
