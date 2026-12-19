import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2495 : Forces 13 101 6 [1,0,3,0,4,0,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f1483162882),(1,p 0x64c62ccb29a688e628d1083122082),(1,p 0x19318b329a689e318a14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2496 : Forces 13 101 6 [1,5,3,0,4,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x3263166595d34c831478c41862083102),(528,p 0x3263166595d344731458a41852082902),(176,p 0x3263166574d344631448841842082102),(529,p 0x3263166554d144631448841842082102),(176,p 0xc98c5974d33cf18c5122106),(528,p 0xc98c5974d13cf18c5122106),(915,p 0x32631655344f3463142108),(176,p 0xc98c5954d13c63182108),(1022,p 0x64c62c9a239ce)] ?_
  decide +kernel

theorem step2497 : Forces 13 101 6 [1,0,3,5,4,0,0,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b32cb29a6418a1cc4162882),(1,p 0x19318b32ca69a2398a18c4122082),(1,p 0xc98c5994d344f18c50e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2498 : Forces 13 101 6 [1,0,3,0,4,5,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(174,p 0x32631665965930e616729120831e3882),(478,p 0x32631665965324e612728f18831a3082),(218,p 0x3263166574cf1ce60e728b10830e1882),(565,p 0xc98c5974d11ce70e1882)] ?_
  decide +kernel

theorem step2499 : Forces 13 101 6 [1,0,3,0,4,0,5,0,0,0,2,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c88e628b1483122082),(1,p 0x3263166554c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step2500 : Forces 13 101 6 [1,0,3,0,4,0,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a990628d1883162882),(222,p 0x326316659312826990628d1883162882),(126,p 0x3263166592d2826890628d1483162882),(159,p 0x326316657292826890628b1483162882),(601,p 0x32631665325282288c628910830e1882),(32,p 0xc98c5994c94a088c630910830e1882),(31,p 0x64c62ca92949118c60e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2501 : Forces 13 101 6 [1,0,3,0,4,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2502 : Forces 13 101 6 [1,0,3,0,4,0,0,0,0,5,2,0] [] Required := by
  refine priced 10000 [(48,p 0x326316318a32caea92629120831a3082),(104,p 0x326316318a32caea92628f1c831a3082),(48,p 0x326316318a32caea90628f1c831a3082),(19,p 0x326316318a32cae890628f1c83162882),(200,p 0x326316318a32cae890628d1883162882),(200,p 0x326316318a32caa890628d1883162882),(19,p 0x326316318a32baa890628d1883162882),(19,p 0x326316318a32ba288e628d1483162882),(57,p 0x326316318a32ba288e628b1483122082),(38,p 0x326316318a32aa288e628b1483122082),(19,p 0x326316318a2aaa288c628b1483122082),(915,p 0x326316318a2a8a278c628910830e1882)] ?_
  decide +kernel

theorem step6426 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step6427 : Forces 13 101 7 [1,6,3,0,4,0,0,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6428 : Forces 13 101 7 [1,0,3,6,4,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step6429 : Forces 13 101 7 [1,0,3,0,4,6,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(776,p 0x6595d324e610728d1883162882),(172,p 0x65955320e610728d18830e1882),(173,p 0x6574d120e610728b14830e1882),(172,p 0x6574d11ce60e728b10830e1882),(431,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step29540 : Forces 13 101 9 [1,0,3,0,4,0,6,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step116718 : Forces 13 101 11 [1,8,3,0,4,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step116719 : Forces 13 101 11 [1,8,3,10,4,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116720 : Forces 13 101 11 [1,8,3,0,4,10,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step116721 : Forces 13 101 11 [1,8,3,0,4,0,6,10,0,0,2,5] [] Required := by
  refine priced 10000 [(833,p 0x1964a4a04a4e44831468a41852082902),(834,p 0x32992940f1cc5162106),(833,p 0x5c94a4318c),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step116722 : Forces 13 101 11 [1,8,3,0,4,0,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step116723 : Forces 13 101 11 [1,8,3,0,4,0,6,0,0,10,2,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step62971 : Forces 13 101 10 [1,8,3,0,4,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116719⟩, True.intro⟩, step116720⟩, True.intro⟩, step116721⟩, step116722⟩, step116723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29541 : Forces 13 101 9 [1,8,3,0,4,0,6,0,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step62971
  decide +kernel

theorem step29542 : Forces 13 101 9 [1,0,3,8,4,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step29543 : Forces 13 101 9 [1,0,3,0,4,8,6,0,0,0,2,5] [] Required := by
  refine priced 500 [(30,p 0x32cb25a0e250612828f1c83162882),(4,p 0x32caa4a0e250610828f1c83162882),(7,p 0xcae990838b14830e1882),(7,p 0xca6890838b10830e1882),(43,p 0xba6421010840e1882)] ?_
  decide +kernel

theorem step62972 : Forces 13 101 10 [1,0,3,0,4,0,6,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186394 : Forces 13 101 12 [1,9,3,0,4,0,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186395 : Forces 13 101 12 [1,9,3,11,4,0,6,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186396 : Forces 13 101 12 [1,9,3,0,4,11,6,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step186397 : Forces 13 101 12 [1,9,3,0,4,0,6,8,11,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step186398 : Forces 13 101 12 [1,9,3,0,4,0,6,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116724 : Forces 13 101 11 [1,9,3,0,4,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step186394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186395⟩, True.intro⟩, step186396⟩, True.intro⟩, True.intro⟩, step186397⟩, step186398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62973 : Forces 13 101 10 [1,9,3,0,4,0,6,8,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step116724
  decide +kernel

theorem step62974 : Forces 13 101 10 [1,0,3,9,4,0,6,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step62975 : Forces 13 101 10 [1,0,3,0,4,9,6,8,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step62976 : Forces 13 101 10 [1,0,3,0,4,0,6,8,9,0,2,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step62977 : Forces 13 101 10 [1,0,3,0,4,0,6,8,0,9,2,5] [] Required := by
  refine priced 4 [(1,p 0x5c94a078e628b14830e1882)] ?_
  decide +kernel

theorem step29544 : Forces 13 101 9 [1,0,3,0,4,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step62972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step62973⟩, True.intro⟩, step62974⟩, True.intro⟩, step62975⟩, True.intro⟩, True.intro⟩, step62976⟩, step62977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29545 : Forces 13 101 9 [1,0,3,0,4,0,6,0,8,0,2,5] [] Required := by
  refine priced 10001 [(238,p 0x32629264b41c992628f1c831a3082),(238,p 0x32629264b41c992628f1c83162882),(953,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step29546 : Forces 13 101 9 [1,0,3,0,4,0,6,0,0,8,2,5] [] Required := by
  refine priced 10000 [(278,p 0x194c841c890628b14830e1882),(1389,p 0x194c841c78e628b14830e1882),(277,p 0x174c841c78e628b14830e1882),(556,p 0x1344841c78c628b14830e1882)] ?_
  decide +kernel

theorem step13610 : Forces 13 101 8 [1,0,3,0,4,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step29540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29541⟩, True.intro⟩, step29542⟩, True.intro⟩, step29543⟩, True.intro⟩, step29544⟩, step29545⟩, step29546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6430 : Forces 13 101 7 [1,0,3,0,4,0,6,0,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13610
  decide +kernel

theorem step29547 : Forces 13 101 9 [1,0,3,0,4,0,0,6,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step29548 : Forces 13 101 9 [1,8,3,0,4,0,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(714,p 0x32c98941344831468c41852082902),(715,p 0xca64a5044f18c5162106),(714,p 0x2e99294113463142108),(714,p 0x25291e318c)] ?_
  decide +kernel

theorem step29549 : Forces 13 101 9 [1,0,3,8,4,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step29550 : Forces 13 101 9 [1,0,3,0,4,8,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(341,p 0x32c98941524e612728d1883162882),(454,p 0x32c98941320e610728d1883162882),(682,p 0x3299294111ce60e728b10830e1882),(228,p 0x2e99294111ce60e1882)] ?_
  decide +kernel

theorem step62978 : Forces 13 101 10 [1,0,3,0,4,0,8,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186399 : Forces 13 101 12 [1,9,3,0,4,0,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186400 : Forces 13 101 12 [1,9,3,11,4,0,8,6,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186401 : Forces 13 101 12 [1,9,3,0,4,11,8,6,0,0,2,5] [] Required := by
  refine priced 4 [(1,p 0x6532528162106),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step186402 : Forces 13 101 12 [1,9,3,0,4,0,8,6,11,0,2,5] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step186403 : Forces 13 101 12 [1,9,3,0,4,0,8,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116725 : Forces 13 101 11 [1,9,3,0,4,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step186399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186400⟩, True.intro⟩, step186401⟩, True.intro⟩, True.intro⟩, step186402⟩, step186403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62979 : Forces 13 101 10 [1,9,3,0,4,0,8,6,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step116725
  decide +kernel

theorem step62980 : Forces 13 101 10 [1,0,3,9,4,0,8,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step62981 : Forces 13 101 10 [1,0,3,0,4,9,8,6,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step62982 : Forces 13 101 10 [1,0,3,0,4,0,8,6,9,0,2,5] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step62983 : Forces 13 101 10 [1,0,3,0,4,0,8,6,0,9,2,5] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c890628d1883162882),(357,p 0x4c94a088e628b14830e1882),(715,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step29551 : Forces 13 101 9 [1,0,3,0,4,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step62978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step62979⟩, True.intro⟩, step62980⟩, True.intro⟩, step62981⟩, True.intro⟩, True.intro⟩, step62982⟩, step62983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29552 : Forces 13 101 9 [1,0,3,0,4,0,0,6,8,0,2,5] [] Required := by
  refine priced 10001 [(333,p 0x32629231482e992628d1883162882),(334,p 0x32629231482e990628d1883162882),(333,p 0x3262922d4826990628d1883162882),(167,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step29553 : Forces 13 101 9 [1,0,3,0,4,0,0,6,0,8,2,5] [] Required := by
  refine priced 10000 [(781,p 0x19312826890628d1883162882),(156,p 0x19312826890628b14830e1882),(782,p 0x4c94a089e318a14840e1882),(469,p 0x1e318c)] ?_
  decide +kernel

theorem step13611 : Forces 13 101 8 [1,0,3,0,4,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step29547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29548⟩, True.intro⟩, step29549⟩, True.intro⟩, step29550⟩, step29551⟩, True.intro⟩, step29552⟩, step29553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6431 : Forces 13 101 7 [1,0,3,0,4,0,0,6,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13611
  decide +kernel

theorem step6432 : Forces 13 101 7 [1,0,3,0,4,0,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6433 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,6,2,5] [] Required := by
  refine priced 10000 [(485,p 0x32cae890628f1883162882),(280,p 0x32ba6890628d1883162882),(112,p 0x329a2890628b14830e1882),(242,p 0x329a278e628b14830e1882),(112,p 0x2e9a278e628b14830e1882),(206,p 0x4d144f18c50e1882),(93,p 0x1144f18c50e1882),(205,p 0x113cd18c50e1882)] ?_
  decide +kernel

theorem step2503 : Forces 13 101 6 [1,0,3,0,4,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6427⟩, True.intro⟩, step6428⟩, True.intro⟩, step6429⟩, step6430⟩, step6431⟩, step6432⟩, step6433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step831 : Forces 13 101 5 [1,0,3,0,4,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2496⟩, True.intro⟩, step2497⟩, True.intro⟩, step2498⟩, step2499⟩, step2500⟩, step2501⟩, step2502⟩, True.intro⟩, step2503⟩
  decide +kernel

theorem step2504 : Forces 13 101 6 [1,0,3,0,0,4,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f1483162882),(1,p 0x64c62ccb29a641cc3cd1083122082),(1,p 0x19318b329a688e730d14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2505 : Forces 13 101 6 [1,5,3,0,0,4,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x3263166595d324e62278c41862083102),(528,p 0x3263166595d320e61e58a41852082902),(176,p 0x3263166574d320e61a48841842082102),(529,p 0x3263166554d120e61a48841842082102),(176,p 0xc98c5974d33c73986922106),(528,p 0xc98c5974d13c73986922106),(915,p 0xc98c5954d11ce71a2108),(176,p 0xc98c5954d11ce7162108),(1022,p 0xc98c59344739c294a)] ?_
  decide +kernel

theorem step2506 : Forces 13 101 6 [1,0,3,5,0,4,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(198,p 0x3263166596592ce622414820a31a3082),(39,p 0x32631665965724e61e39481ca3162882),(237,p 0x3263166595d520e61e314818a3162882),(40,p 0x3263166595d320e61e314818a3122082),(277,p 0x3263166594d320e61e314814a3122082),(39,p 0x3263166594d320e61a314814a3122082),(296,p 0x3263166554d120e61a294814a3122082),(317,p 0x19318b32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step2507 : Forces 13 101 6 [1,0,3,0,5,4,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(174,p 0x32631665965930e616729120831e3882),(478,p 0x32631665965324e612728f18831a3082),(218,p 0x3263166574cf1ce60e728b10830e1882),(565,p 0xc98c5974d11ce70e1882)] ?_
  decide +kernel

theorem step2508 : Forces 13 101 6 [1,0,3,0,0,4,5,0,0,0,2,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c420c3cb1483122082),(1,p 0x3263166554c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step2509 : Forces 13 101 6 [1,0,3,0,0,4,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a49cc44d1883162882),(222,p 0x32631665931282649cc44d1883162882),(126,p 0x3263166592d282641cc44d1483162882),(159,p 0x32631665729282641cc44b1483162882),(601,p 0x32631665325282241cc34910830e1882),(32,p 0xc98c5994c94a041ce2c910830e1882),(31,p 0x3263165494a441ce14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2510 : Forces 13 101 6 [1,0,3,0,0,4,0,0,5,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2511 : Forces 13 101 6 [1,0,3,0,0,4,0,0,0,5,2,0] [] Required := by
  refine priced 10000 [(48,p 0x326316318a32cae51cc4d120831a3082),(104,p 0x326316318a32cae51cc4cf1c831a3082),(48,p 0x326316318a32cae51cc44f1c831a3082),(19,p 0x326316318a32cae41cc44f1c83162882),(200,p 0x326316318a32cae41cc44d1883162882),(200,p 0x326316318a32caa41cc44d1883162882),(19,p 0x326316318a32baa41cc44d1883162882),(19,p 0x326316318a32ba241cc3cd1483162882),(57,p 0x326316318a32ba241cc3cb1483122082),(38,p 0x326316318a32aa241cc3cb1483122082),(19,p 0x326316318a2aaa241cc34b1483122082),(915,p 0x326316318a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6434 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step6435 : Forces 13 101 7 [1,6,3,0,0,4,0,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6436 : Forces 13 101 7 [1,0,3,6,0,4,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step6437 : Forces 13 101 7 [1,0,3,0,6,4,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(776,p 0x6595d324e610728d1883162882),(172,p 0x65955320e610728d18830e1882),(173,p 0x6574d120e610728b14830e1882),(172,p 0x6574d11ce60e728b10830e1882),(431,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step6438 : Forces 13 101 7 [1,0,3,0,0,4,6,0,0,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cd1083122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6439 : Forces 13 101 7 [1,0,3,0,0,4,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x6592d282641cc44d1883122082),(455,p 0x65325282241cc34910830e1882),(454,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step6440 : Forces 13 101 7 [1,0,3,0,0,4,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(937,p 0x64c524ba649cc3cd1883122082),(313,p 0x64c5249a649cc3cd1883122082),(625,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step6441 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,6,2,5] [] Required := by
  refine priced 10001 [(570,p 0x32ca641cc44d1883122082),(63,p 0x32aa641cc3cd1883122082),(253,p 0x32aa241cc3cd1883122082),(63,p 0x329a241cc3cd1083122082),(380,p 0x329a241cc3cb10830e1882),(696,p 0x2689e39cc34910830e1882),(760,p 0x2239ce)] ?_
  decide +kernel

theorem step2512 : Forces 13 101 6 [1,0,3,0,0,4,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6435⟩, True.intro⟩, step6436⟩, step6437⟩, True.intro⟩, step6438⟩, step6439⟩, step6440⟩, step6441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step832 : Forces 13 101 5 [1,0,3,0,0,4,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2505⟩, True.intro⟩, step2506⟩, step2507⟩, True.intro⟩, step2508⟩, step2509⟩, step2510⟩, step2511⟩, True.intro⟩, step2512⟩
  decide +kernel

theorem step833 : Forces 13 101 5 [1,0,3,0,0,0,4,0,0,0,2,0] [] Required := by
  refine priced 16 [(1,p 0x64c62ccb2992839144b1483122082),(1,p 0x64c62ccae99283913cb1483122082),(1,p 0x64c62ccae99283913cb14830e1882)] ?_
  decide +kernel

theorem step834 : Forces 13 101 5 [1,0,3,0,0,0,0,4,0,0,2,0] [] Required := by
  refine priced 10000 [(597,p 0x64c62ccb2625055344d1883162882),(149,p 0x64c62ccb262504d344d1883162882),(75,p 0x64c62cca64a504d13cb1483122082),(373,p 0x64c62cca64a5045134b10830e1882),(75,p 0x64c62cca64a5044f34b10830e1882),(373,p 0x64c62cca64a5044f34910830e1882),(74,p 0x64c62c4a5244d14a50e1882)] ?_
  decide +kernel

theorem step2513 : Forces 13 101 6 [1,0,3,0,0,0,0,0,4,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d344f1483162882),(1,p 0x64c62cc98a4934d13cd1083122082),(1,p 0x64c62c62944d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2514 : Forces 13 101 6 [1,5,3,0,0,0,0,0,4,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x32631664c524ba69a278c41862083102),(528,p 0x32631664c524ba689e58a41852082902),(176,p 0x32631664b5249a689a48841842082102),(529,p 0x32631664a5249a289a48841842082102),(176,p 0x3263162d4a2679e6922106),(528,p 0x3263162d4a2279e6922106),(915,p 0xc98c58a52889e69a2108),(176,p 0xc98c58a52889e6962108),(1022,p 0x32631644739c294a)] ?_
  decide +kernel

theorem step2515 : Forces 13 101 6 [1,0,3,5,0,0,0,0,4,0,2,0] [] Required := by
  refine priced 10004 [(198,p 0x32631664c524cb2ba2414820a31a3082),(39,p 0x32631664c524cae99e39481ca3162882),(237,p 0x32631664c524baa89e314818a3162882),(40,p 0x32631664c524ba689e314818a3122082),(277,p 0x32631664c5249a689e314814a3122082),(39,p 0x32631664c5249a689a314814a3122082),(296,p 0x32631664a5249a289a294814a3122082),(317,p 0x19318b3252924d144d14a4122082)] ?_
  decide +kernel

theorem step2516 : Forces 13 101 6 [1,0,3,0,5,0,0,0,4,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2517 : Forces 13 101 6 [1,0,3,0,0,5,0,0,4,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2518 : Forces 13 101 6 [1,0,3,0,0,0,5,0,4,0,2,0] [] Required := by
  refine priced 10 [(1,p 0x32631664c52499283913cb1483122082),(1,p 0x32631664a52499283913cb14830e1882)] ?_
  decide +kernel

theorem step2519 : Forces 13 101 6 [1,0,3,0,0,0,0,5,4,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631664c524629055344d1883162882),(222,p 0x32631664c52462904d344d1883162882),(126,p 0x32631664c5245a904d144d1483162882),(159,p 0x32631664b52452904d144b1483162882),(601,p 0x64c62c629445134910830e1882),(32,p 0x64c62c629444d2c910830e1882),(31,p 0x64c62c529444d14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2520 : Forces 13 101 6 [1,0,3,0,0,0,0,0,4,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d344f1483162882),(1,p 0x326316318a18c4934d13cd1083122082),(1,p 0x64c62c63144d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6442 : Forces 13 101 7 [1,0,3,0,0,0,0,0,4,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6443 : Forces 13 101 7 [1,6,3,0,0,0,0,0,4,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6444 : Forces 13 101 7 [1,0,3,6,0,0,0,0,4,0,2,5] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step6445 : Forces 13 101 7 [1,0,3,0,6,0,0,0,4,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step29554 : Forces 13 101 9 [1,0,3,0,0,6,0,0,4,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step29555 : Forces 13 101 9 [1,8,3,0,0,6,0,0,4,0,2,5] [] Required := by
  refine priced 9998 [(444,p 0x32629265324e61e68c41852082902),(889,p 0x3262924d320e61e58a41842082102),(111,p 0xc98a4933c73986922106),(1334,p 0x44739c294a)] ?_
  decide +kernel

theorem step29556 : Forces 13 101 9 [1,0,3,8,0,6,0,0,4,0,2,5] [] Required := by
  refine priced 10002 [(238,p 0x32629265324e61e394818a31a3082),(238,p 0x32629265324e61e314818a3122082),(714,p 0x3262924d324e61e314814a3122082),(239,p 0x3262924d324e61a314814a3122082)] ?_
  decide +kernel

theorem step62984 : Forces 13 101 10 [1,0,3,0,8,6,0,0,4,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step62985 : Forces 13 101 10 [1,9,3,0,8,6,0,0,4,0,2,5] [] Required := by
  refine priced 10001 [(882,p 0x1931492e992730839468c41852082902),(589,p 0x64b5249a239cc1ce5122106),(294,p 0x2239ce),(294,p 0x39ce)] ?_
  decide +kernel

theorem step62986 : Forces 13 101 10 [1,0,3,9,8,6,0,0,4,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step62987 : Forces 13 101 10 [1,0,3,0,8,6,9,0,4,0,2,5] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step62988 : Forces 13 101 10 [1,0,3,0,8,6,0,9,4,0,2,5] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f1883162882),(555,p 0x19314918a41324e610728d1483122082)] ?_
  decide +kernel

theorem step62989 : Forces 13 101 10 [1,0,3,0,8,6,0,0,4,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f1483162882),(1,p 0x4d320e60e728d1083122082),(1,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step29557 : Forces 13 101 9 [1,0,3,0,8,6,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step62984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step62985⟩, True.intro⟩, step62986⟩, True.intro⟩, True.intro⟩, step62987⟩, step62988⟩, True.intro⟩, step62989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29558 : Forces 13 101 9 [1,0,3,0,0,6,8,0,4,0,2,5] [] Required := by
  refine priced 10003 [(1429,p 0x32629254941c4a0c3cd1483122082),(714,p 0x14a50a1082)] ?_
  decide +kernel

theorem step29559 : Forces 13 101 9 [1,0,3,0,0,6,0,8,4,0,2,5] [] Required := by
  refine priced 10002 [(597,p 0x32629231482a49cc4cf1883162882),(448,p 0x32629231482649cc3cd1483122082),(74,p 0x98e730d10840e1882),(1120,p 0xa1082)] ?_
  decide +kernel

theorem step29560 : Forces 13 101 9 [1,0,3,0,0,6,0,0,4,8,2,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13612 : Forces 13 101 8 [1,0,3,0,0,6,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step29554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29555⟩, True.intro⟩, step29556⟩, step29557⟩, True.intro⟩, step29558⟩, step29559⟩, True.intro⟩, step29560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6446 : Forces 13 101 7 [1,0,3,0,0,6,0,0,4,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13612
  decide +kernel

theorem step6447 : Forces 13 101 7 [1,0,3,0,0,0,6,0,4,0,2,5] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6448 : Forces 13 101 7 [1,0,3,0,0,0,0,6,4,0,2,5] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step6449 : Forces 13 101 7 [1,0,3,0,0,0,0,0,4,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2521 : Forces 13 101 6 [1,0,3,0,0,0,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step6442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6443⟩, True.intro⟩, step6444⟩, step6445⟩, step6446⟩, step6447⟩, step6448⟩, True.intro⟩, step6449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step835 : Forces 13 101 5 [1,0,3,0,0,0,0,0,4,0,2,0] [] Required := by
  refine splitGap ?_ step2513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2514⟩, True.intro⟩, step2515⟩, step2516⟩, step2517⟩, step2518⟩, step2519⟩, True.intro⟩, step2520⟩, True.intro⟩, step2521⟩
  decide +kernel

theorem step836 : Forces 13 101 5 [1,0,3,0,0,0,0,0,0,4,2,0] [] Required := by
  refine priced 10000 [(48,p 0x64c62c63146595d54d120831a3082),(104,p 0x64c62c63146595d54cf1c831a3082),(48,p 0x64c62c63146595d544f1c831a3082),(19,p 0x64c62c63146595d144f1c83162882),(200,p 0x64c62c63146595d144d1883162882),(200,p 0x64c62c631465955144d1883162882),(19,p 0x64c62c631465755144d1883162882),(19,p 0x64c62c63146574513cd1483162882),(57,p 0x64c62c63146574513cb1483122082),(38,p 0x64c62c63146554513cb1483122082),(19,p 0x64c62c631455545134b1483122082),(915,p 0x64c62c631455144f34910830e1882)] ?_
  decide +kernel

theorem step2522 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step2523 : Forces 13 101 6 [1,5,3,0,0,0,0,0,0,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step2524 : Forces 13 101 6 [1,0,3,5,0,0,0,0,0,0,2,4] [] Required := by
  refine priced 10004 [(198,p 0xcb2cb2ba2414820a31a3082),(39,p 0xcb2cae99e39481ca3162882),(237,p 0xcb2baa89e314818a3162882),(40,p 0xcb2ba689e314818a3122082),(277,p 0xcb29a689e314814a3122082),(39,p 0xcb29a689a314814a3122082),(296,p 0xcaa9a289a294814a3122082),(317,p 0x6554d144d14a4122082)] ?_
  decide +kernel

theorem step13613 : Forces 13 101 8 [1,0,3,0,5,0,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step13614 : Forces 13 101 8 [1,7,3,0,5,0,0,0,0,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x6594d344731468a41852082902),(2500,p 0x5d344f3463142108),(2500,p 0x9a239ce)] ?_
  decide +kernel

theorem step13615 : Forces 13 101 8 [1,0,3,7,5,0,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

end Pure13L101
