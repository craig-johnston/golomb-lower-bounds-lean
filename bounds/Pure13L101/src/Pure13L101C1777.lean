import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19744 : Forces 13 101 8 [2,1,0,0,5,6,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step19745 : Forces 13 101 8 [2,1,7,0,5,6,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(487,p 0xcb2caea92730939478c41862083102),(225,p 0xcb2cae990730839468c41862082902),(599,p 0x6595534473982908),(75,p 0x32baa89e39cc),(224,p 0x32ba689e39cc),(375,p 0xcae9a239ce),(300,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step19746 : Forces 13 101 8 [2,1,0,7,5,6,0,0,0,0,0,4] [] Required := by
  refine priced 42 [(2,p 0xcb2cb2a92730839441c834618830c2),(2,p 0xcb2cae992730839439c82c518828c2),(1,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step19747 : Forces 13 101 8 [2,1,0,0,5,6,7,0,0,0,0,4] [] Required := by
  refine priced 9999 [(476,p 0xcb2cb25a0e29061282913c718838c2),(714,p 0x32cae990838b1c318818c2),(239,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step44395 : Forces 13 101 9 [2,1,0,0,5,6,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44396 : Forces 13 101 9 [2,1,8,0,5,6,0,7,0,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step44397 : Forces 13 101 9 [2,1,0,8,5,6,0,7,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44398 : Forces 13 101 9 [2,1,0,0,5,6,8,7,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44399 : Forces 13 101 9 [2,1,0,0,5,6,0,7,8,0,0,4] [] Required := by
  refine priced 10000 [(89,p 0x659314918a41930e616729334618830c2),(711,p 0x659314918a41528e612728d34618830c2),(133,p 0x32c94a48a52088e73091c318818c2)] ?_
  decide +kernel

theorem step44400 : Forces 13 101 9 [2,1,0,0,5,6,0,7,0,8,0,4] [] Required := by
  refine priced 9999 [(294,p 0x64c5a8c98941528e612729134618830c2),(98,p 0x64c5a8c98941528e612728f34618830c2),(294,p 0x64c5a8c98941524e612728f34618830c2),(392,p 0x64c5a8a9294111ce60e728b1c318818c2),(197,p 0x18b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step91535 : Forces 13 101 10 [2,1,0,0,5,6,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91536 : Forces 13 101 10 [2,1,9,0,5,6,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91537 : Forces 13 101 10 [2,1,0,9,5,6,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91538 : Forces 13 101 10 [2,1,0,0,5,6,9,7,0,0,8,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step91539 : Forces 13 101 10 [2,1,0,0,5,6,0,7,9,0,8,4] [] Required := by
  refine priced 10002 [(198,p 0x19314918a41728e612728f34618828c2),(516,p 0x19314918a41524e612728d34618828c2),(199,p 0x19314918a41524e612728d2c518828c2),(79,p 0x64b52488e730b1c318818c2),(40,p 0xb52839ce1c318818c2)] ?_
  decide +kernel

theorem step155004 : Forces 13 101 11 [2,1,0,0,5,6,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155005 : Forces 13 101 11 [2,1,10,0,5,6,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step155006 : Forces 13 101 11 [2,1,0,10,5,6,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step155007 : Forces 13 101 11 [2,1,0,0,5,6,10,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155008 : Forces 13 101 11 [2,1,0,0,5,6,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91540 : Forces 13 101 10 [2,1,0,0,5,6,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step155004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155005⟩, step155006⟩, True.intro⟩, True.intro⟩, step155007⟩, True.intro⟩, step155008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44401 : Forces 13 101 9 [2,1,0,0,5,6,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91536⟩, step91537⟩, True.intro⟩, True.intro⟩, step91538⟩, True.intro⟩, step91539⟩, step91540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19748 : Forces 13 101 8 [2,1,0,0,5,6,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44396⟩, step44397⟩, True.intro⟩, True.intro⟩, step44398⟩, True.intro⟩, step44399⟩, step44400⟩, step44401⟩, True.intro⟩
  decide +kernel

theorem step19749 : Forces 13 101 8 [2,1,0,0,5,6,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44402 : Forces 13 101 9 [2,1,0,0,5,6,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44403 : Forces 13 101 9 [2,1,8,0,5,6,0,0,0,7,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step44404 : Forces 13 101 9 [2,1,0,8,5,6,0,0,0,7,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step44405 : Forces 13 101 9 [2,1,0,0,5,6,8,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step44406 : Forces 13 101 9 [2,1,0,0,5,6,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941524e612728f34618830c2),(666,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44407 : Forces 13 101 9 [2,1,0,0,5,6,0,0,8,7,0,4] [] Required := by
  refine priced 10005 [(556,p 0x64c5a862d265524e612728f34618830c2),(555,p 0x64c5a862d24d11ce60e728d1c318818c2),(556,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91541 : Forces 13 101 10 [2,1,0,0,5,6,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step91542 : Forces 13 101 10 [2,1,9,0,5,6,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91543 : Forces 13 101 10 [2,1,0,9,5,6,0,0,0,7,8,4] [] Required := by
  refine priced 10002 [(667,p 0xcb2a92730839441c834618830c2),(666,p 0x5d344739839ca1c318818c2)] ?_
  decide +kernel

theorem step91544 : Forces 13 101 10 [2,1,0,0,5,6,9,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155009 : Forces 13 101 11 [2,1,0,0,5,6,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155010 : Forces 13 101 11 [2,1,10,0,5,6,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step155011 : Forces 13 101 11 [2,1,0,10,5,6,0,9,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155012 : Forces 13 101 11 [2,1,0,0,5,6,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155013 : Forces 13 101 11 [2,1,0,0,5,6,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91545 : Forces 13 101 10 [2,1,0,0,5,6,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step155009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155010⟩, step155011⟩, True.intro⟩, True.intro⟩, step155012⟩, True.intro⟩, step155013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91546 : Forces 13 101 10 [2,1,0,0,5,6,0,0,9,7,8,4] [] Required := by
  refine priced 10005 [(556,p 0x65524e612728f34618830c2),(555,p 0x4d11ce60e728d1c318818c2),(556,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step44408 : Forces 13 101 9 [2,1,0,0,5,6,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91542⟩, step91543⟩, True.intro⟩, True.intro⟩, step91544⟩, step91545⟩, step91546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19750 : Forces 13 101 8 [2,1,0,0,5,6,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44403⟩, step44404⟩, True.intro⟩, True.intro⟩, step44405⟩, step44406⟩, step44407⟩, True.intro⟩, step44408⟩, True.intro⟩
  decide +kernel

theorem step19751 : Forces 13 101 8 [2,1,0,0,5,6,0,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step8987 : Forces 13 101 7 [2,1,0,0,5,6,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19745⟩, step19746⟩, True.intro⟩, True.intro⟩, step19747⟩, step19748⟩, step19749⟩, step19750⟩, step19751⟩, True.intro⟩
  decide +kernel

end Pure13L101
