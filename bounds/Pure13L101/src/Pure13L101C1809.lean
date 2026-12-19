import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19960 : Forces 13 101 8 [2,1,0,0,0,6,0,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19961 : Forces 13 101 8 [2,1,7,0,0,6,0,0,5,0,0,4] [] Required := by
  refine priced 9997 [(109,p 0xcb2629265528e62668c41862083102),(434,p 0xcb2629265524e62268c41862083102),(435,p 0xcae52924d11ce61a48841842082102),(652,p 0xcae52924cf1ce61a2108),(1087,p 0x32529444f1ce6162108),(109,p 0x32529444739c294a)] ?_
  decide +kernel

theorem step19962 : Forces 13 101 8 [2,1,0,7,0,6,0,0,5,0,0,4] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step45095 : Forces 13 101 9 [2,1,0,0,7,6,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step45096 : Forces 13 101 9 [2,1,8,0,7,6,0,0,5,0,0,4] [] Required := by
  refine priced 9999 [(355,p 0x659314932a94730939468c41862083102),(59,p 0x659314932a94730939468c41862082902),(355,p 0x65931492e990730739468c41862082902),(474,p 0x32b94a4933c73982108),(710,p 0xc94a5113c73982108),(473,p 0x64a52889e39cc)] ?_
  decide +kernel

theorem step45097 : Forces 13 101 9 [2,1,0,8,7,6,0,0,5,0,0,4] [] Required := by
  refine priced 9998 [(500,p 0x659314932a94730939441c834618830c2),(333,p 0x65931492e992730839439c834618830c2),(500,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step45098 : Forces 13 101 9 [2,1,0,0,7,6,8,0,5,0,0,4] [] Required := by
  refine priced 10003 [(702,p 0x659314932520e290612828f34618830c2),(351,p 0x6592d4912840b1c318818c2),(175,p 0x65729491084091c318818c2)] ?_
  decide +kernel

theorem step45099 : Forces 13 101 9 [2,1,0,0,7,6,0,8,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step45100 : Forces 13 101 9 [2,1,0,0,7,6,0,0,5,8,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step92999 : Forces 13 101 10 [2,1,0,0,7,6,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93000 : Forces 13 101 10 [2,1,9,0,7,6,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93001 : Forces 13 101 10 [2,1,0,9,7,6,0,0,5,0,8,4] [] Required := by
  refine priced 10005 [(435,p 0x19314932a92730939439c834618830c2),(435,p 0x19314932a92730839439c834618828c2),(869,p 0xa52839ce)] ?_
  decide +kernel

theorem step155995 : Forces 13 101 11 [2,1,0,0,7,6,9,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155996 : Forces 13 101 11 [2,1,10,0,7,6,9,0,5,0,8,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step155997 : Forces 13 101 11 [2,1,0,10,7,6,9,0,5,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155998 : Forces 13 101 11 [2,1,0,0,7,6,9,10,5,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step155999 : Forces 13 101 11 [2,1,0,0,7,6,9,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step93002 : Forces 13 101 10 [2,1,0,0,7,6,9,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step155995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155996⟩, step155997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155998⟩, True.intro⟩, step155999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93003 : Forces 13 101 10 [2,1,0,0,7,6,0,9,5,0,8,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step93004 : Forces 13 101 10 [2,1,0,0,7,6,0,0,5,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step45101 : Forces 13 101 9 [2,1,0,0,7,6,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step92999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93000⟩, step93001⟩, True.intro⟩, True.intro⟩, step93002⟩, step93003⟩, True.intro⟩, step93004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19963 : Forces 13 101 8 [2,1,0,0,7,6,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45096⟩, step45097⟩, True.intro⟩, True.intro⟩, step45098⟩, step45099⟩, True.intro⟩, step45100⟩, step45101⟩, True.intro⟩
  decide +kernel

theorem step45102 : Forces 13 101 9 [2,1,0,0,0,6,7,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step45103 : Forces 13 101 9 [2,1,8,0,0,6,7,0,5,0,0,4] [] Required := by
  refine priced 10000 [(172,p 0x659314932520e29062678e41872083102),(1380,p 0x6592d49264a0e21061e58841842082102),(345,p 0xcaa529221081a2108),(172,p 0x32529421081a2108),(345,p 0xc94a508420314a)] ?_
  decide +kernel

theorem step45104 : Forces 13 101 9 [2,1,0,8,0,6,7,0,5,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step93005 : Forces 13 101 10 [2,1,0,0,8,6,7,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step93006 : Forces 13 101 10 [2,1,9,0,8,6,7,0,5,0,0,4] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step93007 : Forces 13 101 10 [2,1,0,9,8,6,7,0,5,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step93008 : Forces 13 101 10 [2,1,0,0,8,6,7,9,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step93009 : Forces 13 101 10 [2,1,0,0,8,6,7,0,5,9,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step93010 : Forces 13 101 10 [2,1,0,0,8,6,7,0,5,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45105 : Forces 13 101 9 [2,1,0,0,8,6,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step93005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93006⟩, step93007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93008⟩, True.intro⟩, step93009⟩, step93010⟩, True.intro⟩
  decide +kernel

theorem step45106 : Forces 13 101 9 [2,1,0,0,0,6,7,8,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step45107 : Forces 13 101 9 [2,1,0,0,0,6,7,0,5,8,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step93011 : Forces 13 101 10 [2,1,0,0,0,6,7,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93012 : Forces 13 101 10 [2,1,9,0,0,6,7,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93013 : Forces 13 101 10 [2,1,0,9,0,6,7,0,5,0,8,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step156000 : Forces 13 101 11 [2,1,0,0,9,6,7,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156001 : Forces 13 101 11 [2,1,10,0,9,6,7,0,5,0,8,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step156002 : Forces 13 101 11 [2,1,0,10,9,6,7,0,5,0,8,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step156003 : Forces 13 101 11 [2,1,0,0,9,6,7,10,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156004 : Forces 13 101 11 [2,1,0,0,9,6,7,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step93014 : Forces 13 101 10 [2,1,0,0,9,6,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step156000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156001⟩, step156002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156003⟩, True.intro⟩, step156004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93015 : Forces 13 101 10 [2,1,0,0,0,6,7,9,5,0,8,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step93016 : Forces 13 101 10 [2,1,0,0,0,6,7,0,5,9,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step45108 : Forces 13 101 9 [2,1,0,0,0,6,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step93011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93012⟩, step93013⟩, step93014⟩, True.intro⟩, True.intro⟩, step93015⟩, True.intro⟩, step93016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19964 : Forces 13 101 8 [2,1,0,0,0,6,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45103⟩, step45104⟩, step45105⟩, True.intro⟩, True.intro⟩, step45106⟩, True.intro⟩, step45107⟩, step45108⟩, True.intro⟩
  decide +kernel

theorem step19965 : Forces 13 101 8 [2,1,0,0,0,6,0,7,5,0,0,4] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step19966 : Forces 13 101 8 [2,1,0,0,0,6,0,0,5,7,0,4] [] Required := by
  refine priced 10002 [(294,p 0xc98b50c5a4caa51cc44f34618830c2),(662,p 0xc98b50c5a4aa641cc3cd24418820c2),(294,p 0xc98b50c5a4aa241cc3cd24318818c2),(221,p 0xc98b50c5a4aa239cc3cd24318818c2),(147,p 0x64c5a889e39cc3491c318818c2)] ?_
  decide +kernel

theorem step45109 : Forces 13 101 9 [2,1,0,0,0,6,0,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45110 : Forces 13 101 9 [2,1,8,0,0,6,0,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step93017 : Forces 13 101 10 [2,1,0,8,0,6,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93018 : Forces 13 101 10 [2,1,9,8,0,6,0,0,5,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step156005 : Forces 13 101 11 [2,1,0,8,9,6,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step156006 : Forces 13 101 11 [2,1,10,8,9,6,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156007 : Forces 13 101 11 [2,1,0,8,9,6,10,0,5,0,7,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524c9483894184a0a34618830c2),(833,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step156008 : Forces 13 101 11 [2,1,0,8,9,6,0,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156009 : Forces 13 101 11 [2,1,0,8,9,6,0,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step93019 : Forces 13 101 10 [2,1,0,8,9,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156007⟩, step156008⟩, True.intro⟩, step156009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93020 : Forces 13 101 10 [2,1,0,8,0,6,9,0,5,0,7,4] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step93021 : Forces 13 101 10 [2,1,0,8,0,6,0,9,5,0,7,4] [] Required := by
  refine priced 51 [(2,p 0x19314918a41524e622394834618830c2),(1,p 0x19314918a41524e62239482c518828c2),(3,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step93022 : Forces 13 101 10 [2,1,0,8,0,6,0,0,5,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45111 : Forces 13 101 9 [2,1,0,8,0,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step93017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93018⟩, True.intro⟩, step93019⟩, True.intro⟩, step93020⟩, step93021⟩, True.intro⟩, step93022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93023 : Forces 13 101 10 [2,1,0,0,8,6,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93024 : Forces 13 101 10 [2,1,9,0,8,6,0,0,5,0,7,4] [] Required := by
  refine priced 10000 [(625,p 0x19314932a92730939478c41862083102),(208,p 0x1931492698e730739458841842082102),(834,p 0xb94a4933c73982108),(416,p 0x39ce)] ?_
  decide +kernel

theorem step156010 : Forces 13 101 11 [2,1,0,9,8,6,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step156011 : Forces 13 101 11 [2,1,10,9,8,6,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156012 : Forces 13 101 11 [2,1,0,9,8,6,10,0,5,0,7,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524c9483894184a0a34618830c2),(833,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step156013 : Forces 13 101 11 [2,1,0,9,8,6,0,10,5,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step156014 : Forces 13 101 11 [2,1,0,9,8,6,0,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step93025 : Forces 13 101 10 [2,1,0,9,8,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156012⟩, step156013⟩, True.intro⟩, step156014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156015 : Forces 13 101 11 [2,1,0,0,8,6,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156016 : Forces 13 101 11 [2,1,10,0,8,6,9,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333237 : Forces 13 101 13 [2,1,0,10,8,6,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333238 : Forces 13 101 13 [2,1,12,10,8,6,9,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333239 : Forces 13 101 13 [2,1,0,10,8,6,9,12,5,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333240 : Forces 13 101 13 [2,1,0,10,8,6,9,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step237891 : Forces 13 101 12 [2,1,0,10,8,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step333237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333239⟩, True.intro⟩, step333240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156017 : Forces 13 101 11 [2,1,0,10,8,6,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237891
  decide +kernel

theorem step156018 : Forces 13 101 11 [2,1,0,0,8,6,9,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step156019 : Forces 13 101 11 [2,1,0,0,8,6,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93026 : Forces 13 101 10 [2,1,0,0,8,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156016⟩, step156017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156018⟩, True.intro⟩, step156019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93027 : Forces 13 101 10 [2,1,0,0,8,6,0,9,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step93028 : Forces 13 101 10 [2,1,0,0,8,6,0,0,5,9,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step45112 : Forces 13 101 9 [2,1,0,0,8,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step93023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93024⟩, step93025⟩, True.intro⟩, True.intro⟩, step93026⟩, step93027⟩, True.intro⟩, step93028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93029 : Forces 13 101 10 [2,1,0,0,0,6,8,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93030 : Forces 13 101 10 [2,1,9,0,0,6,8,0,5,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step93031 : Forces 13 101 10 [2,1,0,9,0,6,8,0,5,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step156020 : Forces 13 101 11 [2,1,0,0,9,6,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156021 : Forces 13 101 11 [2,1,10,0,9,6,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333241 : Forces 13 101 13 [2,1,0,10,9,6,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333242 : Forces 13 101 13 [2,1,12,10,9,6,8,0,5,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step333243 : Forces 13 101 13 [2,1,0,10,9,6,8,12,5,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step333244 : Forces 13 101 13 [2,1,0,10,9,6,8,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step237892 : Forces 13 101 12 [2,1,0,10,9,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step333241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333243⟩, True.intro⟩, step333244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156022 : Forces 13 101 11 [2,1,0,10,9,6,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237892
  decide +kernel

theorem step156023 : Forces 13 101 11 [2,1,0,0,9,6,8,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156024 : Forces 13 101 11 [2,1,0,0,9,6,8,0,5,10,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93032 : Forces 13 101 10 [2,1,0,0,9,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156021⟩, step156022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156023⟩, True.intro⟩, step156024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93033 : Forces 13 101 10 [2,1,0,0,0,6,8,9,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step93034 : Forces 13 101 10 [2,1,0,0,0,6,8,0,5,9,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step45113 : Forces 13 101 9 [2,1,0,0,0,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step93029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93030⟩, step93031⟩, step93032⟩, True.intro⟩, True.intro⟩, step93033⟩, True.intro⟩, step93034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93035 : Forces 13 101 10 [2,1,0,0,0,6,0,8,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93036 : Forces 13 101 10 [2,1,9,0,0,6,0,8,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e62268c41862083102),(2,p 0x192d4914a41320e61a58841842082102),(3,p 0x52941ce7162108),(1,p 0x14a50739c294a),(3,p 0x739c294a)] ?_
  decide +kernel

theorem step93037 : Forces 13 101 10 [2,1,0,9,0,6,0,8,5,0,7,4] [] Required := by
  refine priced 10000 [(120,p 0x19314918a41728e626414834618830c2),(482,p 0x19314918a41524e622394834618828c2),(241,p 0x19314916a41324e61e314824418820c2),(302,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step93038 : Forces 13 101 10 [2,1,0,0,9,6,0,8,5,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step93039 : Forces 13 101 10 [2,1,0,0,0,6,9,8,5,0,7,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step93040 : Forces 13 101 10 [2,1,0,0,0,6,0,8,5,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45114 : Forces 13 101 9 [2,1,0,0,0,6,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step93035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93036⟩, step93037⟩, step93038⟩, True.intro⟩, step93039⟩, True.intro⟩, True.intro⟩, step93040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45115 : Forces 13 101 9 [2,1,0,0,0,6,0,0,5,8,7,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19967 : Forces 13 101 8 [2,1,0,0,0,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step45109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45110⟩, step45111⟩, step45112⟩, True.intro⟩, step45113⟩, step45114⟩, True.intro⟩, step45115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9024 : Forces 13 101 7 [2,1,0,0,0,6,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step19960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19961⟩, step19962⟩, step19963⟩, True.intro⟩, step19964⟩, step19965⟩, True.intro⟩, step19966⟩, step19967⟩, True.intro⟩
  decide +kernel

end Pure13L101
