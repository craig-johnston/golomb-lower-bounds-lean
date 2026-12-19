import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18052 : Forces 13 101 8 [1,5,4,0,0,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a278a41852082902),(1,p 0x1964c5249a689e68841842082102),(1,p 0x64c5289a279a2908)] ?_
  decide +kernel

theorem step18053 : Forces 13 101 8 [1,5,4,7,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 40 [(1,p 0xcb262926533cd18a40a51852882942),(1,p 0x1964c524aa679a2948),(2,p 0x1954a5249a679a2948),(7,p 0x1954a52499e79a2948),(3,p 0x65529492679e294a)] ?_
  decide +kernel

theorem step40096 : Forces 13 101 9 [1,5,4,0,7,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step40097 : Forces 13 101 9 [1,5,4,8,7,0,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step40098 : Forces 13 101 9 [1,5,4,0,7,8,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x65931492a992730739468c41852082902),(1923,p 0x32a94a4933c73982108),(385,p 0xcaa52924c739c2108),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step222937 : Forces 13 101 12 [1,5,4,0,7,0,8,0,3,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step222938 : Forces 13 101 12 [1,5,4,11,7,0,8,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step316499 : Forces 13 101 13 [1,5,4,0,7,11,8,0,3,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step316500 : Forces 13 101 13 [1,5,4,12,7,11,8,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316501 : Forces 13 101 13 [1,5,4,0,7,11,8,12,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step316502 : Forces 13 101 13 [1,5,4,0,7,11,8,0,3,12,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step386096 : Forces 13 101 14 [1,5,4,0,7,11,8,0,3,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386097 : Forces 13 101 14 [1,5,4,13,7,11,8,0,3,0,12,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386098 : Forces 13 101 14 [1,5,4,0,7,11,8,13,3,0,12,2] [] Required := by
  refine priced 9 [(1,p 0x19314914a40a51c68a41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step440644 : Forces 13 101 16 [1,5,4,0,7,11,8,0,3,13,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step440645 : Forces 13 101 16 [1,5,4,15,7,11,8,0,3,13,12,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step440646 : Forces 13 101 16 [1,5,4,0,7,11,8,15,3,13,12,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step423293 : Forces 13 101 15 [1,5,4,0,7,11,8,0,3,13,12,2] [] Required := by
  refine splitGap ?_ step440644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386099 : Forces 13 101 14 [1,5,4,0,7,11,8,0,3,13,12,2] [] Required := by
  refine advance 10 12 ?_ step423293
  decide +kernel

theorem step316503 : Forces 13 101 13 [1,5,4,0,7,11,8,0,3,0,12,2] [] Required := by
  refine splitGap ?_ step386096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386098⟩, True.intro⟩, step386099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222939 : Forces 13 101 12 [1,5,4,0,7,11,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step316499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316501⟩, True.intro⟩, step316502⟩, step316503⟩, True.intro⟩
  decide +kernel

theorem step222940 : Forces 13 101 12 [1,5,4,0,7,0,8,11,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468a41852082902),(1,p 0x18b5863182108)] ?_
  decide +kernel

theorem step222941 : Forces 13 101 12 [1,5,4,0,7,0,8,0,3,11,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d431692a520e4c731468a41852082902),(417,p 0x3262d431692a4a0e3c731458a41842082102),(1250,p 0x18b588420318c)] ?_
  decide +kernel

theorem step222942 : Forces 13 101 12 [1,5,4,0,7,0,8,0,3,0,11,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e4c731468a41852082902),(2,p 0x14a508420318c)] ?_
  decide +kernel

theorem step144508 : Forces 13 101 11 [1,5,4,0,7,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step222937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222938⟩, True.intro⟩, step222939⟩, True.intro⟩, step222940⟩, True.intro⟩, step222941⟩, step222942⟩, True.intro⟩
  decide +kernel

theorem step83517 : Forces 13 101 10 [1,5,4,0,7,0,8,0,3,0,0,2] [] Required := by
  refine advance 0 3 ?_ step144508
  decide +kernel

theorem step40099 : Forces 13 101 9 [1,5,4,0,7,0,8,0,3,0,0,2] [] Required := by
  refine advance 1 3 ?_ step83517
  decide +kernel

theorem step40100 : Forces 13 101 9 [1,5,4,0,7,0,0,8,3,0,0,2] [] Required := by
  refine priced 10003 [(256,p 0x659314918a4154c931468c41862083102),(513,p 0x659314918a4154c931468a41852082902),(257,p 0x659314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step40101 : Forces 13 101 9 [1,5,4,0,7,0,0,0,3,8,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265554931478c41862083102),(885,p 0x64c5a862d25533c731458a41842082102),(208,p 0x19316a18b4954cf1cc5162106),(469,p 0x316b2279a318a),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step40102 : Forces 13 101 9 [1,5,4,0,7,0,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step18054 : Forces 13 101 8 [1,5,4,0,7,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40097⟩, True.intro⟩, step40098⟩, step40099⟩, step40100⟩, True.intro⟩, step40101⟩, step40102⟩, True.intro⟩
  decide +kernel

theorem step18055 : Forces 13 101 8 [1,5,4,0,0,7,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0xcb2629255324e61e68c41852082902),(1579,p 0x32a94a4933c73986922106),(263,p 0xcaa52924cf1ce61a2108),(1053,p 0xcaa52924cf1ce6162108),(263,p 0x32a94a4931ce7162108),(263,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step40103 : Forces 13 101 9 [1,5,4,0,0,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step40104 : Forces 13 101 9 [1,5,4,8,0,0,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step222943 : Forces 13 101 12 [1,5,4,0,8,0,7,0,3,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step222944 : Forces 13 101 12 [1,5,4,11,8,0,7,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step316504 : Forces 13 101 13 [1,5,4,0,8,11,7,0,3,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step316505 : Forces 13 101 13 [1,5,4,12,8,11,7,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step316506 : Forces 13 101 13 [1,5,4,0,8,11,7,12,3,0,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316507 : Forces 13 101 13 [1,5,4,0,8,11,7,0,3,12,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step386100 : Forces 13 101 14 [1,5,4,0,8,11,7,0,3,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386101 : Forces 13 101 14 [1,5,4,13,8,11,7,0,3,0,12,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386102 : Forces 13 101 14 [1,5,4,0,8,11,7,13,3,0,12,2] [] Required := by
  refine priced 9 [(1,p 0x19314914a40a51c68a41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step440647 : Forces 13 101 16 [1,5,4,0,8,11,7,0,3,13,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step440648 : Forces 13 101 16 [1,5,4,15,8,11,7,0,3,13,12,2] [] Required := by
  refine collision 2 5 9 12 27 ?_
  decide +kernel

theorem step440649 : Forces 13 101 16 [1,5,4,0,8,11,7,15,3,13,12,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step423294 : Forces 13 101 15 [1,5,4,0,8,11,7,0,3,13,12,2] [] Required := by
  refine splitGap ?_ step440647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386103 : Forces 13 101 14 [1,5,4,0,8,11,7,0,3,13,12,2] [] Required := by
  refine advance 10 12 ?_ step423294
  decide +kernel

theorem step316508 : Forces 13 101 13 [1,5,4,0,8,11,7,0,3,0,12,2] [] Required := by
  refine splitGap ?_ step386100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386102⟩, True.intro⟩, step386103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222945 : Forces 13 101 12 [1,5,4,0,8,11,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step316504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316506⟩, True.intro⟩, step316507⟩, step316508⟩, True.intro⟩
  decide +kernel

theorem step222946 : Forces 13 101 12 [1,5,4,0,8,0,7,11,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468a41852082902),(1,p 0x18b5863182108)] ?_
  decide +kernel

theorem step222947 : Forces 13 101 12 [1,5,4,0,8,0,7,0,3,11,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d431692a520e4c731468a41852082902),(417,p 0x3262d431692a4a0e3c731458a41842082102),(1250,p 0x18b588420318c)] ?_
  decide +kernel

theorem step316509 : Forces 13 101 13 [1,5,4,0,8,0,7,0,3,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316510 : Forces 13 101 13 [1,5,4,12,8,0,7,0,3,0,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step423295 : Forces 13 101 15 [1,5,4,0,8,12,7,0,3,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423296 : Forces 13 101 15 [1,5,4,14,8,12,7,0,3,0,11,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step440650 : Forces 13 101 16 [1,5,4,0,8,12,7,14,3,0,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440651 : Forces 13 101 16 [1,5,4,15,8,12,7,14,3,0,11,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step447945 : Forces 13 101 17 [1,5,4,0,8,12,7,14,3,15,11,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step447946 : Forces 13 101 17 [1,5,4,16,8,12,7,14,3,15,11,2] [] Required := by
  refine collision 2 5 9 12 28 ?_
  decide +kernel

theorem step440652 : Forces 13 101 16 [1,5,4,0,8,12,7,14,3,15,11,2] [] Required := by
  refine splitGap ?_ step447945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423297 : Forces 13 101 15 [1,5,4,0,8,12,7,14,3,0,11,2] [] Required := by
  refine splitGap ?_ step440650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423298 : Forces 13 101 15 [1,5,4,0,8,12,7,0,3,14,11,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step386104 : Forces 13 101 14 [1,5,4,0,8,12,7,0,3,0,11,2] [] Required := by
  refine splitGap ?_ step423295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423297⟩, True.intro⟩, step423298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316511 : Forces 13 101 13 [1,5,4,0,8,12,7,0,3,0,11,2] [] Required := by
  refine advance 10 12 ?_ step386104
  decide +kernel

theorem step316512 : Forces 13 101 13 [1,5,4,0,8,0,7,12,3,0,11,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e4c731458a41852082902)] ?_
  decide +kernel

theorem step316513 : Forces 13 101 13 [1,5,4,0,8,0,7,0,3,12,11,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step222948 : Forces 13 101 12 [1,5,4,0,8,0,7,0,3,0,11,2] [] Required := by
  refine splitGap ?_ step316509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316510⟩, True.intro⟩, step316511⟩, True.intro⟩, step316512⟩, True.intro⟩, step316513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144509 : Forces 13 101 11 [1,5,4,0,8,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step222943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222944⟩, True.intro⟩, step222945⟩, True.intro⟩, step222946⟩, True.intro⟩, step222947⟩, step222948⟩, True.intro⟩
  decide +kernel

theorem step83518 : Forces 13 101 10 [1,5,4,0,8,0,7,0,3,0,0,2] [] Required := by
  refine advance 0 3 ?_ step144509
  decide +kernel

theorem step40105 : Forces 13 101 9 [1,5,4,0,8,0,7,0,3,0,0,2] [] Required := by
  refine advance 1 3 ?_ step83518
  decide +kernel

theorem step40106 : Forces 13 101 9 [1,5,4,0,0,8,7,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4894206922106)] ?_
  decide +kernel

theorem step40107 : Forces 13 101 9 [1,5,4,0,0,0,7,8,3,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x659294914a40a51c8a258a41842082102),(2,p 0x64a5286962108)] ?_
  decide +kernel

theorem step40108 : Forces 13 101 9 [1,5,4,0,0,0,7,0,3,8,0,2] [] Required := by
  refine priced 10003 [(333,p 0x64c5a862d254a41c99e78a41852082902),(223,p 0x64c5a862d254a41c99e58841842082102),(1111,p 0x64c5a862d254941c79e58841842082102),(1555,p 0x1a294a)] ?_
  decide +kernel

theorem step40109 : Forces 13 101 9 [1,5,4,0,0,0,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step18056 : Forces 13 101 8 [1,5,4,0,0,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40104⟩, step40105⟩, step40106⟩, True.intro⟩, step40107⟩, True.intro⟩, step40108⟩, step40109⟩, True.intro⟩
  decide +kernel

theorem step18057 : Forces 13 101 8 [1,5,4,0,0,0,0,7,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 10 ?_
  decide +kernel

theorem step18058 : Forces 13 101 8 [1,5,4,0,0,0,0,0,3,7,0,2] [] Required := by
  refine collision 0 3 8 10 10 ?_
  decide +kernel

theorem step18059 : Forces 13 101 8 [1,5,4,0,0,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step8324 : Forces 13 101 7 [1,5,4,0,0,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18053⟩, step18054⟩, step18055⟩, step18056⟩, step18057⟩, True.intro⟩, step18058⟩, step18059⟩, True.intro⟩
  decide +kernel

theorem step3191 : Forces 13 101 6 [1,5,4,0,0,0,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step8324
  decide +kernel

theorem step3192 : Forces 13 101 6 [1,0,4,5,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

end Pure13L101
