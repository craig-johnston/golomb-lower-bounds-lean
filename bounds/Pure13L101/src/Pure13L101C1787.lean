import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19824 : Forces 13 101 8 [2,1,0,0,0,5,0,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19825 : Forces 13 101 8 [2,1,7,0,0,5,0,0,6,0,0,4] [] Required := by
  refine priced 9997 [(109,p 0xcb2629265528e62668c41862083102),(434,p 0xcb2629265524e62268c41862083102),(435,p 0xcae52924d11ce61a48841842082102),(652,p 0xcae52924cf1ce61a2108),(1087,p 0x32529444f1ce6162108),(109,p 0x32529444739c294a)] ?_
  decide +kernel

theorem step19826 : Forces 13 101 8 [2,1,0,7,0,5,0,0,6,0,0,4] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step44619 : Forces 13 101 9 [2,1,0,0,7,5,0,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step44620 : Forces 13 101 9 [2,1,8,0,7,5,0,0,6,0,0,4] [] Required := by
  refine priced 9999 [(355,p 0x659314932a94730939468c41862083102),(59,p 0x659314932a94730939468c41862082902),(355,p 0x65931492e990730739468c41862082902),(474,p 0x32b94a4933c73982108),(710,p 0xc94a5113c73982108),(473,p 0x64a52889e39cc)] ?_
  decide +kernel

theorem step44621 : Forces 13 101 9 [2,1,0,8,7,5,0,0,6,0,0,4] [] Required := by
  refine priced 9998 [(500,p 0x659314932a94730939441c834618830c2),(333,p 0x65931492e992730839439c834618830c2),(500,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step44622 : Forces 13 101 9 [2,1,0,0,7,5,8,0,6,0,0,4] [] Required := by
  refine priced 10003 [(222,p 0x6593149325a0e290612828f34618830c2),(445,p 0x65931492e520e250612828f34618830c2),(666,p 0x1964b524990838b1c318818c2)] ?_
  decide +kernel

theorem step44623 : Forces 13 101 9 [2,1,0,0,7,5,0,8,6,0,0,4] [] Required := by
  refine priced 10000 [(89,p 0x659314918a41930e616729334618830c2),(711,p 0x659314918a41528e612728d34618830c2),(133,p 0x32c94a48a52088e73091c318818c2)] ?_
  decide +kernel

theorem step44624 : Forces 13 101 9 [2,1,0,0,7,5,0,0,6,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x64c5a862d265528e612728f34618830c2),(666,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44625 : Forces 13 101 9 [2,1,0,0,7,5,0,0,6,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step19827 : Forces 13 101 8 [2,1,0,0,7,5,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step44619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44620⟩, step44621⟩, True.intro⟩, True.intro⟩, step44622⟩, step44623⟩, True.intro⟩, step44624⟩, step44625⟩, True.intro⟩
  decide +kernel

theorem step44626 : Forces 13 101 9 [2,1,0,0,0,5,7,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step44627 : Forces 13 101 9 [2,1,8,0,0,5,7,0,6,0,0,4] [] Required := by
  refine priced 10000 [(172,p 0x659314932520e29062678e41872083102),(1380,p 0x6592d49264a0e21061e58841842082102),(345,p 0xcaa529221081a2108),(172,p 0x32529421081a2108),(345,p 0xc94a508420314a)] ?_
  decide +kernel

theorem step44628 : Forces 13 101 9 [2,1,0,8,0,5,7,0,6,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step91943 : Forces 13 101 10 [2,1,0,0,8,5,7,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step91944 : Forces 13 101 10 [2,1,9,0,8,5,7,0,6,0,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step91945 : Forces 13 101 10 [2,1,0,9,8,5,7,0,6,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step91946 : Forces 13 101 10 [2,1,0,0,8,5,7,9,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step91947 : Forces 13 101 10 [2,1,0,0,8,5,7,0,6,9,0,4] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316932520e290612828f34618830c2),(370,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step91948 : Forces 13 101 10 [2,1,0,0,8,5,7,0,6,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44629 : Forces 13 101 9 [2,1,0,0,8,5,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step91943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91944⟩, step91945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91946⟩, True.intro⟩, step91947⟩, step91948⟩, True.intro⟩
  decide +kernel

theorem step44630 : Forces 13 101 9 [2,1,0,0,0,5,7,8,6,0,0,4] [] Required := by
  refine priced 10000 [(435,p 0x32c98a48c520528e4cf34618828c2),(217,p 0x1964c52452903cd2c518820c2),(218,p 0x1964c52452903cd24418820c2),(434,p 0xcb262923cb24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step44631 : Forces 13 101 9 [2,1,0,0,0,5,7,0,6,8,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step44632 : Forces 13 101 9 [2,1,0,0,0,5,7,0,6,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step19828 : Forces 13 101 8 [2,1,0,0,0,5,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step44626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44627⟩, step44628⟩, step44629⟩, True.intro⟩, True.intro⟩, step44630⟩, True.intro⟩, step44631⟩, step44632⟩, True.intro⟩
  decide +kernel

theorem step19829 : Forces 13 101 8 [2,1,0,0,0,5,0,7,6,0,0,4] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step19830 : Forces 13 101 8 [2,1,0,0,0,5,0,0,6,7,0,4] [] Required := by
  refine priced 10002 [(294,p 0xc98b50c5a4caa51cc44f34618830c2),(662,p 0xc98b50c5a4aa641cc3cd24418820c2),(294,p 0xc98b50c5a4aa241cc3cd24318818c2),(221,p 0xc98b50c5a4aa239cc3cd24318818c2),(147,p 0x64c5a889e39cc3491c318818c2)] ?_
  decide +kernel

theorem step44633 : Forces 13 101 9 [2,1,0,0,0,5,0,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44634 : Forces 13 101 9 [2,1,8,0,0,5,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step91949 : Forces 13 101 10 [2,1,0,8,0,5,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91950 : Forces 13 101 10 [2,1,9,8,0,5,0,0,6,0,7,4] [] Required := by
  refine priced 10000 [(526,p 0x1931492a992730f18a40c51852882942),(1053,p 0x64c5249a641cc3462902946),(1053,p 0x2239ce)] ?_
  decide +kernel

theorem step155312 : Forces 13 101 11 [2,1,0,8,9,5,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step155313 : Forces 13 101 11 [2,1,10,8,9,5,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155314 : Forces 13 101 11 [2,1,0,8,9,5,10,0,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155315 : Forces 13 101 11 [2,1,0,8,9,5,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155316 : Forces 13 101 11 [2,1,0,8,9,5,0,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step91951 : Forces 13 101 10 [2,1,0,8,9,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155314⟩, step155315⟩, True.intro⟩, step155316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91952 : Forces 13 101 10 [2,1,0,8,0,5,9,0,6,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step91953 : Forces 13 101 10 [2,1,0,8,0,5,0,9,6,0,7,4] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step91954 : Forces 13 101 10 [2,1,0,8,0,5,0,0,6,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44635 : Forces 13 101 9 [2,1,0,8,0,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step91949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91950⟩, True.intro⟩, step91951⟩, True.intro⟩, step91952⟩, step91953⟩, True.intro⟩, step91954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91955 : Forces 13 101 10 [2,1,0,0,8,5,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91956 : Forces 13 101 10 [2,1,9,0,8,5,0,0,6,0,7,4] [] Required := by
  refine priced 10000 [(625,p 0x19314932a92730939478c41862083102),(208,p 0x1931492698e730739458841842082102),(834,p 0xb94a4933c73982108),(416,p 0x39ce)] ?_
  decide +kernel

theorem step155317 : Forces 13 101 11 [2,1,0,9,8,5,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step155318 : Forces 13 101 11 [2,1,10,9,8,5,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155319 : Forces 13 101 11 [2,1,0,9,8,5,10,0,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155320 : Forces 13 101 11 [2,1,0,9,8,5,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155321 : Forces 13 101 11 [2,1,0,9,8,5,0,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step91957 : Forces 13 101 10 [2,1,0,9,8,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155319⟩, step155320⟩, True.intro⟩, step155321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155322 : Forces 13 101 11 [2,1,0,0,8,5,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155323 : Forces 13 101 11 [2,1,10,0,8,5,9,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332598 : Forces 13 101 13 [2,1,0,10,8,5,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332599 : Forces 13 101 13 [2,1,12,10,8,5,9,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step332600 : Forces 13 101 13 [2,1,0,10,8,5,9,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step332601 : Forces 13 101 13 [2,1,0,10,8,5,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step237103 : Forces 13 101 12 [2,1,0,10,8,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step332598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332600⟩, True.intro⟩, step332601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155324 : Forces 13 101 11 [2,1,0,10,8,5,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237103
  decide +kernel

theorem step155325 : Forces 13 101 11 [2,1,0,0,8,5,9,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155326 : Forces 13 101 11 [2,1,0,0,8,5,9,0,6,10,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step91958 : Forces 13 101 10 [2,1,0,0,8,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155323⟩, step155324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155325⟩, True.intro⟩, step155326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155327 : Forces 13 101 11 [2,1,0,0,8,5,0,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step155328 : Forces 13 101 11 [2,1,10,0,8,5,0,9,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155329 : Forces 13 101 11 [2,1,0,10,8,5,0,9,6,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155330 : Forces 13 101 11 [2,1,0,0,8,5,10,9,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step155331 : Forces 13 101 11 [2,1,0,0,8,5,0,9,6,10,7,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step91959 : Forces 13 101 10 [2,1,0,0,8,5,0,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step155327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155328⟩, step155329⟩, True.intro⟩, True.intro⟩, step155330⟩, True.intro⟩, True.intro⟩, step155331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91960 : Forces 13 101 10 [2,1,0,0,8,5,0,0,6,9,7,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44636 : Forces 13 101 9 [2,1,0,0,8,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step91955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91956⟩, step91957⟩, True.intro⟩, True.intro⟩, step91958⟩, step91959⟩, True.intro⟩, step91960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91961 : Forces 13 101 10 [2,1,0,0,0,5,8,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step91962 : Forces 13 101 10 [2,1,9,0,0,5,8,0,6,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x529425081a2108)] ?_
  decide +kernel

theorem step91963 : Forces 13 101 10 [2,1,0,9,0,5,8,0,6,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155332 : Forces 13 101 11 [2,1,0,0,9,5,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155333 : Forces 13 101 11 [2,1,10,0,9,5,8,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155334 : Forces 13 101 11 [2,1,0,10,9,5,8,0,6,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155335 : Forces 13 101 11 [2,1,0,0,9,5,8,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155336 : Forces 13 101 11 [2,1,0,0,9,5,8,0,6,10,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step91964 : Forces 13 101 10 [2,1,0,0,9,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155333⟩, step155334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155335⟩, True.intro⟩, step155336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91965 : Forces 13 101 10 [2,1,0,0,0,5,8,9,6,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step91966 : Forces 13 101 10 [2,1,0,0,0,5,8,0,6,9,7,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44637 : Forces 13 101 9 [2,1,0,0,0,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step91961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91962⟩, step91963⟩, step91964⟩, True.intro⟩, True.intro⟩, step91965⟩, True.intro⟩, step91966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91967 : Forces 13 101 10 [2,1,0,0,0,5,0,8,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91968 : Forces 13 101 10 [2,1,9,0,0,5,0,8,6,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step91969 : Forces 13 101 10 [2,1,0,9,0,5,0,8,6,0,7,4] [] Required := by
  refine priced 51 [(2,p 0x19314918a41524e622394834618830c2),(1,p 0x19314918a41524e62239482c518828c2),(3,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step91970 : Forces 13 101 10 [2,1,0,0,9,5,0,8,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step91971 : Forces 13 101 10 [2,1,0,0,0,5,9,8,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step91972 : Forces 13 101 10 [2,1,0,0,0,5,0,8,6,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44638 : Forces 13 101 9 [2,1,0,0,0,5,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step91967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91968⟩, step91969⟩, step91970⟩, True.intro⟩, step91971⟩, True.intro⟩, True.intro⟩, step91972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44639 : Forces 13 101 9 [2,1,0,0,0,5,0,0,6,8,7,4] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19831 : Forces 13 101 8 [2,1,0,0,0,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step44633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44634⟩, step44635⟩, step44636⟩, True.intro⟩, step44637⟩, step44638⟩, True.intro⟩, step44639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8999 : Forces 13 101 7 [2,1,0,0,0,5,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step19824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19825⟩, step19826⟩, step19827⟩, True.intro⟩, step19828⟩, step19829⟩, True.intro⟩, step19830⟩, step19831⟩, True.intro⟩
  decide +kernel

theorem step19832 : Forces 13 101 8 [2,1,0,0,0,5,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19833 : Forces 13 101 8 [2,1,7,0,0,5,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(467,p 0xc98b51965528e62268c41862083102),(533,p 0xc98b51955120e61e58841842082102),(133,p 0xc98b51545120e61e58841842082102),(134,p 0x64c5a8aa2890730f24420c2104),(666,p 0xc96b51344f1ce61a2108)] ?_
  decide +kernel

theorem step44640 : Forces 13 101 9 [2,1,0,7,0,5,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44641 : Forces 13 101 9 [2,1,8,7,0,5,0,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step44642 : Forces 13 101 9 [2,1,0,7,8,5,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step91973 : Forces 13 101 10 [2,1,0,7,0,5,8,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91974 : Forces 13 101 10 [2,1,9,7,0,5,8,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step91975 : Forces 13 101 10 [2,1,0,7,9,5,8,0,0,6,0,4] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step91976 : Forces 13 101 10 [2,1,0,7,0,5,8,9,0,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step91977 : Forces 13 101 10 [2,1,0,7,0,5,8,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91978 : Forces 13 101 10 [2,1,0,7,0,5,8,0,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44643 : Forces 13 101 9 [2,1,0,7,0,5,8,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step91973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91974⟩, True.intro⟩, step91975⟩, True.intro⟩, True.intro⟩, step91976⟩, step91977⟩, True.intro⟩, step91978⟩, True.intro⟩
  decide +kernel

theorem step44644 : Forces 13 101 9 [2,1,0,7,0,5,0,8,0,6,0,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8c98941728e622414834618830c2),(208,p 0x64c5a8c94941320e61e314824418820c2),(625,p 0x64c5a8b94941120e61e314824418820c2),(208,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step44645 : Forces 13 101 9 [2,1,0,7,0,5,0,0,8,6,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step91979 : Forces 13 101 10 [2,1,0,7,0,5,0,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91980 : Forces 13 101 10 [2,1,9,7,0,5,0,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91981 : Forces 13 101 10 [2,1,0,7,9,5,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91982 : Forces 13 101 10 [2,1,0,7,0,5,9,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step155337 : Forces 13 101 11 [2,1,0,7,0,5,0,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155338 : Forces 13 101 11 [2,1,10,7,0,5,0,9,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step155339 : Forces 13 101 11 [2,1,0,7,10,5,0,9,0,6,8,4] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step237104 : Forces 13 101 12 [2,1,0,7,0,5,10,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237105 : Forces 13 101 12 [2,1,11,7,0,5,10,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237106 : Forces 13 101 12 [2,1,0,7,11,5,10,9,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237107 : Forces 13 101 12 [2,1,0,7,0,5,10,9,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step155340 : Forces 13 101 11 [2,1,0,7,0,5,10,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step237104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237105⟩, True.intro⟩, step237106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155341 : Forces 13 101 11 [2,1,0,7,0,5,0,9,10,6,8,4] [] Required := by
  refine priced 10002 [(1250,p 0x1320e61e394824418820c2),(417,p 0x111ce61a314824418820c2)] ?_
  decide +kernel

theorem step91983 : Forces 13 101 10 [2,1,0,7,0,5,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step155337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155338⟩, True.intro⟩, step155339⟩, True.intro⟩, step155340⟩, True.intro⟩, step155341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91984 : Forces 13 101 10 [2,1,0,7,0,5,0,0,9,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44646 : Forces 13 101 9 [2,1,0,7,0,5,0,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step91979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91980⟩, True.intro⟩, step91981⟩, True.intro⟩, step91982⟩, step91983⟩, step91984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19834 : Forces 13 101 8 [2,1,0,7,0,5,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44641⟩, True.intro⟩, step44642⟩, True.intro⟩, step44643⟩, step44644⟩, step44645⟩, True.intro⟩, step44646⟩, True.intro⟩
  decide +kernel

theorem step44647 : Forces 13 101 9 [2,1,0,0,7,5,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44648 : Forces 13 101 9 [2,1,8,0,7,5,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839478c41862083102),(715,p 0x3262d45513c73982108),(357,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step44649 : Forces 13 101 9 [2,1,0,8,7,5,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step44650 : Forces 13 101 9 [2,1,0,0,7,5,8,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91985 : Forces 13 101 10 [2,1,0,0,7,5,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91986 : Forces 13 101 10 [2,1,9,0,7,5,0,8,0,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step91987 : Forces 13 101 10 [2,1,0,9,7,5,0,8,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step91988 : Forces 13 101 10 [2,1,0,0,7,5,9,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91989 : Forces 13 101 10 [2,1,0,0,7,5,0,8,9,6,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step155342 : Forces 13 101 11 [2,1,0,0,7,5,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155343 : Forces 13 101 11 [2,1,10,0,7,5,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155344 : Forces 13 101 11 [2,1,0,10,7,5,0,8,0,6,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155345 : Forces 13 101 11 [2,1,0,0,7,5,10,8,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155346 : Forces 13 101 11 [2,1,0,0,7,5,0,8,10,6,9,4] [] Required := by
  refine priced 10003 [(667,p 0x1528e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91990 : Forces 13 101 10 [2,1,0,0,7,5,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step155342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155343⟩, step155344⟩, True.intro⟩, True.intro⟩, step155345⟩, True.intro⟩, step155346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44651 : Forces 13 101 9 [2,1,0,0,7,5,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step91985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91986⟩, step91987⟩, True.intro⟩, True.intro⟩, step91988⟩, True.intro⟩, step91989⟩, True.intro⟩, step91990⟩, True.intro⟩
  decide +kernel

theorem step44652 : Forces 13 101 9 [2,1,0,0,7,5,0,0,8,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x64c5a862d265528e612728f34618830c2),(666,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44653 : Forces 13 101 9 [2,1,0,0,7,5,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step19835 : Forces 13 101 8 [2,1,0,0,7,5,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44648⟩, step44649⟩, True.intro⟩, True.intro⟩, step44650⟩, step44651⟩, step44652⟩, True.intro⟩, step44653⟩, True.intro⟩
  decide +kernel

end Pure13L101
