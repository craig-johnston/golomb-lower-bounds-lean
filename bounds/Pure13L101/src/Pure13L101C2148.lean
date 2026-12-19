import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10014 : Forces 13 101 7 [3,4,0,0,0,1,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10015 : Forces 13 101 7 [3,4,6,0,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(256,p 0xcb2629265528e62678c41862083102),(257,p 0xcb2629255324e61e68c41862082102),(513,p 0xcb2629255324e61e68841842082102),(512,p 0x32b94a4933c73986922106),(257,p 0xc94a5113c7398314a),(1282,p 0x5ad6)] ?_
  decide +kernel

theorem step10016 : Forces 13 101 7 [3,4,0,6,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(102,p 0xcb2629265528e626414834618830c2),(204,p 0xcb2629265528e622394834618830c2),(102,p 0xcb2629265528e622394834618820c2),(204,p 0xcb2629265324e61e394834418820c2),(612,p 0xcb262924d320e61e314824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step10017 : Forces 13 101 7 [3,4,0,0,6,1,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10018 : Forces 13 101 7 [3,4,0,0,0,1,6,0,5,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step10019 : Forces 13 101 7 [3,4,0,0,0,1,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step10020 : Forces 13 101 7 [3,4,0,0,0,1,0,0,5,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99415 : Forces 13 101 10 [3,4,0,0,0,1,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165510 : Forces 13 101 11 [3,4,9,0,0,1,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step165511 : Forces 13 101 11 [3,4,9,10,0,1,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(392,p 0x1931493299273111ca40c51862883142),(588,p 0x32629255324e61e3148),(393,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step165512 : Forces 13 101 11 [3,4,9,0,10,1,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932992730939478c41862083102),(2,p 0xb94a4933c73982108),(1,p 0x14a5113c73982108)] ?_
  decide +kernel

theorem step165513 : Forces 13 101 11 [3,4,9,0,0,1,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step252800 : Forces 13 101 12 [3,4,9,0,0,1,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step252801 : Forces 13 101 12 [3,4,9,11,0,1,0,10,5,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc98a48c52099273111ca40c51862883142),(869,p 0x19314914a41324e61e3148)] ?_
  decide +kernel

theorem step252802 : Forces 13 101 12 [3,4,9,0,11,1,0,10,5,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520992730839468c41862083102),(3,p 0xc98a48c520992730839468c41842082102),(4,p 0x52943c73982108)] ?_
  decide +kernel

theorem step252803 : Forces 13 101 12 [3,4,9,0,0,1,11,10,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e68841842082102),(1428,p 0x294a162108),(1429,p 0x294a)] ?_
  decide +kernel

theorem step252804 : Forces 13 101 12 [3,4,9,0,0,1,0,10,5,11,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step165514 : Forces 13 101 11 [3,4,9,0,0,1,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step252800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252801⟩, step252802⟩, True.intro⟩, step252803⟩, True.intro⟩, True.intro⟩, step252804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165515 : Forces 13 101 11 [3,4,9,0,0,1,0,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step99416 : Forces 13 101 10 [3,4,9,0,0,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step165510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165511⟩, step165512⟩, True.intro⟩, step165513⟩, step165514⟩, True.intro⟩, step165515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165516 : Forces 13 101 11 [3,4,0,9,0,1,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165517 : Forces 13 101 11 [3,4,10,9,0,1,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(392,p 0x1931493299273111ca40c51862883142),(588,p 0x32629255324e61e3148),(393,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step165518 : Forces 13 101 11 [3,4,0,9,10,1,0,0,5,0,6,2] [] Required := by
  refine priced 68 [(3,p 0x19314932a94730939439c834618830c2),(1,p 0x19314932992730939439c834618830c2),(2,p 0x1931492a992730739439c824418820c2),(2,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step165519 : Forces 13 101 11 [3,4,0,9,0,1,10,0,5,0,6,2] [] Required := by
  refine priced 10006 [(159,p 0x19314932520e29062649483c718838c2),(635,p 0x1931492a4a0e25061e394824418820c2),(635,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step165520 : Forces 13 101 11 [3,4,0,9,0,1,0,10,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step165521 : Forces 13 101 11 [3,4,0,9,0,1,0,0,5,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99417 : Forces 13 101 10 [3,4,0,9,0,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step165516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165517⟩, True.intro⟩, step165518⟩, True.intro⟩, step165519⟩, step165520⟩, True.intro⟩, step165521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252805 : Forces 13 101 12 [3,4,0,0,9,1,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348827 : Forces 13 101 13 [3,4,11,0,9,1,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348828 : Forces 13 101 13 [3,4,11,12,9,1,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step432036 : Forces 13 101 15 [3,4,11,0,9,1,12,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432037 : Forces 13 101 15 [3,4,11,14,9,1,12,0,5,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x64c524c9283894184a0a),(417,p 0x64c5244a10)] ?_
  decide +kernel

theorem step449247 : Forces 13 101 17 [3,4,11,0,9,1,12,14,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449248 : Forces 13 101 17 [3,4,11,16,9,1,12,14,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step449249 : Forces 13 101 17 [3,4,11,0,9,1,12,14,5,16,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step444487 : Forces 13 101 16 [3,4,11,0,9,1,12,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step449247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432038 : Forces 13 101 15 [3,4,11,0,9,1,12,14,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step444487
  decide +kernel

theorem step432039 : Forces 13 101 15 [3,4,11,0,9,1,12,0,5,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403764 : Forces 13 101 14 [3,4,11,0,9,1,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step432036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432038⟩, True.intro⟩, step432039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348829 : Forces 13 101 13 [3,4,11,0,9,1,12,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step403764
  decide +kernel

theorem step403765 : Forces 13 101 14 [3,4,11,0,9,1,0,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403766 : Forces 13 101 14 [3,4,11,13,9,1,0,12,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403767 : Forces 13 101 14 [3,4,11,0,9,1,13,12,5,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314814a38a51878c41862083102),(1539,p 0x5294)] ?_
  decide +kernel

theorem step403768 : Forces 13 101 14 [3,4,11,0,9,1,0,12,5,13,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step348830 : Forces 13 101 13 [3,4,11,0,9,1,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step403765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403766⟩, True.intro⟩, True.intro⟩, step403767⟩, True.intro⟩, True.intro⟩, step403768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348831 : Forces 13 101 13 [3,4,11,0,9,1,0,0,5,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step252806 : Forces 13 101 12 [3,4,11,0,9,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step348827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348828⟩, True.intro⟩, True.intro⟩, step348829⟩, step348830⟩, True.intro⟩, step348831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252807 : Forces 13 101 12 [3,4,0,11,9,1,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c834618830c2),(147,p 0x19314932992730839439c834418820c2),(147,p 0x1931492e992730839439c834418820c2),(589,p 0xc98a49344839839ca24318818c2)] ?_
  decide +kernel

theorem step403769 : Forces 13 101 14 [3,4,0,0,9,1,11,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step432040 : Forces 13 101 15 [3,4,13,0,9,1,11,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432041 : Forces 13 101 15 [3,4,13,14,9,1,11,0,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c524c9283894184a0a)] ?_
  decide +kernel

theorem step444488 : Forces 13 101 16 [3,4,13,0,9,1,11,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444489 : Forces 13 101 16 [3,4,13,15,9,1,11,14,5,0,6,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step444490 : Forces 13 101 16 [3,4,13,0,9,1,11,14,5,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step432042 : Forces 13 101 15 [3,4,13,0,9,1,11,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step444488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432043 : Forces 13 101 15 [3,4,13,0,9,1,11,0,5,14,6,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step403770 : Forces 13 101 14 [3,4,13,0,9,1,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step432040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432042⟩, True.intro⟩, step432043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432044 : Forces 13 101 15 [3,4,0,13,9,1,11,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step432045 : Forces 13 101 15 [3,4,14,13,9,1,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step432046 : Forces 13 101 15 [3,4,0,13,9,1,11,14,5,0,6,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step432047 : Forces 13 101 15 [3,4,0,13,9,1,11,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step403771 : Forces 13 101 14 [3,4,0,13,9,1,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step432044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432046⟩, True.intro⟩, step432047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403772 : Forces 13 101 14 [3,4,0,0,9,1,11,13,5,0,6,2] [] Required := by
  refine priced 9994 [(545,p 0xc98a48c520628e314614a2933c718830c2),(182,p 0x19314914a40d24318818c2)] ?_
  decide +kernel

theorem step403773 : Forces 13 101 14 [3,4,0,0,9,1,11,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348832 : Forces 13 101 13 [3,4,0,0,9,1,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step403769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403770⟩, step403771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403772⟩, True.intro⟩, step403773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252808 : Forces 13 101 12 [3,4,0,0,9,1,11,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step348832
  decide +kernel

theorem step348833 : Forces 13 101 13 [3,4,0,0,9,1,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348834 : Forces 13 101 13 [3,4,12,0,9,1,0,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348835 : Forces 13 101 13 [3,4,0,12,9,1,0,11,5,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step348836 : Forces 13 101 13 [3,4,0,0,9,1,12,11,5,0,6,2] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step348837 : Forces 13 101 13 [3,4,0,0,9,1,0,11,5,12,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step252809 : Forces 13 101 12 [3,4,0,0,9,1,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step348833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348834⟩, step348835⟩, True.intro⟩, True.intro⟩, step348836⟩, True.intro⟩, True.intro⟩, step348837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252810 : Forces 13 101 12 [3,4,0,0,9,1,0,0,5,11,6,2] [] Required := by
  refine priced 11 [(1,p 0x4d120e60e728d24318818c2),(1,p 0x4cf1ce60e728d24318818c2),(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step165522 : Forces 13 101 11 [3,4,0,0,9,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step252805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252806⟩, step252807⟩, True.intro⟩, True.intro⟩, step252808⟩, step252809⟩, True.intro⟩, step252810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99418 : Forces 13 101 10 [3,4,0,0,9,1,0,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step165522
  decide +kernel

theorem step99419 : Forces 13 101 10 [3,4,0,0,0,1,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c3cd24418820c2),(833,p 0x314a)] ?_
  decide +kernel

theorem step99420 : Forces 13 101 10 [3,4,0,0,0,1,0,9,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cf34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99421 : Forces 13 101 10 [3,4,0,0,0,1,0,0,5,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48773 : Forces 13 101 9 [3,4,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step99415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99416⟩, step99417⟩, step99418⟩, True.intro⟩, step99419⟩, step99420⟩, True.intro⟩, step99421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21413 : Forces 13 101 8 [3,4,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48773
  decide +kernel

theorem step10021 : Forces 13 101 7 [3,4,0,0,0,1,0,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21413
  decide +kernel

theorem step3983 : Forces 13 101 6 [3,4,0,0,0,1,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step10014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10015⟩, step10016⟩, step10017⟩, True.intro⟩, step10018⟩, step10019⟩, True.intro⟩, step10020⟩, step10021⟩, True.intro⟩
  decide +kernel

theorem step10022 : Forces 13 101 7 [3,4,0,0,0,1,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10023 : Forces 13 101 7 [3,4,6,0,0,1,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0xc98b51965528e62278c41862083102),(416,p 0xc98b51955120e61e68841842082102),(278,p 0x64c5a8aa6890730f24420c2104),(139,p 0x3262d45534483987922106),(486,p 0x3262d45513c73986922106),(139,p 0x3262d45513c7398314a),(625,p 0x4210)] ?_
  decide +kernel

theorem step10024 : Forces 13 101 7 [3,4,0,6,0,1,0,0,0,5,0,2] [] Required := by
  refine priced 9998 [(208,p 0xc98b51965528e622414834618830c2),(209,p 0xc98b51955324e61e394824418820c2),(625,p 0xc98b51955120e61e394824418820c2),(208,p 0xc98b51955120e61e314824418820c2),(208,p 0xc98b51555120e61e314824418820c2),(625,p 0xc5ac4210)] ?_
  decide +kernel

theorem step10025 : Forces 13 101 7 [3,4,0,0,6,1,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10026 : Forces 13 101 7 [3,4,0,0,0,1,6,0,0,5,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step48774 : Forces 13 101 9 [3,4,0,0,0,1,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48775 : Forces 13 101 9 [3,4,8,0,0,1,0,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941324e62268c41862083102),(2,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step48776 : Forces 13 101 9 [3,4,0,8,0,1,0,6,0,5,0,2] [] Required := by
  refine priced 9998 [(347,p 0x64c5a8c98941528e622414834618830c2),(139,p 0x64c5a8c98941528e622394824418820c2),(833,p 0x64c5a8b94941120e61e314824418820c2),(70,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step48777 : Forces 13 101 9 [3,4,0,0,8,1,0,6,0,5,0,2] [] Required := by
  refine priced 9997 [(588,p 0x64c5a8c98941528e612728f34618830c2),(588,p 0x64c5a8a94941120e60e728d24318818c2),(589,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step48778 : Forces 13 101 9 [3,4,0,0,0,1,8,6,0,5,0,2] [] Required := by
  refine priced 10003 [(435,p 0x64c5a8c98940c49c624c4d13c618830c2),(435,p 0x19316a2a4a503cd24418820c2),(434,p 0x19316a2a4a5034924318818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step48779 : Forces 13 101 9 [3,4,0,0,0,1,0,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99422 : Forces 13 101 10 [3,4,0,0,0,1,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99423 : Forces 13 101 10 [3,4,9,0,0,1,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step252811 : Forces 13 101 12 [3,4,0,9,0,1,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252812 : Forces 13 101 12 [3,4,11,9,0,1,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step252813 : Forces 13 101 12 [3,4,0,9,11,1,0,6,0,5,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252814 : Forces 13 101 12 [3,4,0,9,0,1,11,6,0,5,8,2] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step252815 : Forces 13 101 12 [3,4,0,9,0,1,0,6,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165523 : Forces 13 101 11 [3,4,0,9,0,1,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step252811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252812⟩, True.intro⟩, step252813⟩, True.intro⟩, step252814⟩, True.intro⟩, step252815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99424 : Forces 13 101 10 [3,4,0,9,0,1,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step165523
  decide +kernel

theorem step99425 : Forces 13 101 10 [3,4,0,0,9,1,0,6,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99426 : Forces 13 101 10 [3,4,0,0,0,1,9,6,0,5,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99427 : Forces 13 101 10 [3,4,0,0,0,1,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step48780 : Forces 13 101 9 [3,4,0,0,0,1,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step99422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99423⟩, step99424⟩, step99425⟩, True.intro⟩, step99426⟩, True.intro⟩, step99427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21414 : Forces 13 101 8 [3,4,0,0,0,1,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step48774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48775⟩, step48776⟩, step48777⟩, True.intro⟩, step48778⟩, True.intro⟩, step48779⟩, True.intro⟩, step48780⟩, True.intro⟩
  decide +kernel

theorem step10027 : Forces 13 101 7 [3,4,0,0,0,1,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step21414
  decide +kernel

theorem step10028 : Forces 13 101 7 [3,4,0,0,0,1,0,0,6,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step10029 : Forces 13 101 7 [3,4,0,0,0,1,0,0,0,5,6,2] [] Required := by
  refine priced 40 [(5,p 0x32aa241cc3cd24418820c2),(1,p 0x32aa241cc3cd24318818c2),(2,p 0x2a8a241cc3cd1c318818c2),(4,p 0x4210)] ?_
  decide +kernel

theorem step3984 : Forces 13 101 6 [3,4,0,0,0,1,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step10022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10023⟩, step10024⟩, step10025⟩, True.intro⟩, step10026⟩, step10027⟩, step10028⟩, True.intro⟩, step10029⟩, True.intro⟩
  decide +kernel

theorem step3985 : Forces 13 101 6 [3,4,0,0,0,1,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step3986 : Forces 13 101 6 [3,0,4,0,0,1,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step3987 : Forces 13 101 6 [3,5,4,0,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(323,p 0x1965965528e62268c41862083102),(161,p 0x1965965324e62268c41862083102),(322,p 0x196574d120e61a48841842082102),(323,p 0xcb2aa6890730d24420c2104),(323,p 0x6575533c73986922106),(161,p 0x6554d33c73986922106),(968,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step3988 : Forces 13 101 6 [3,0,4,5,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3989 : Forces 13 101 6 [3,0,4,0,5,1,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3990 : Forces 13 101 6 [3,0,4,0,0,1,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x196594c941c4a0c3cd1883122082),(1,p 0x196554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step3991 : Forces 13 101 6 [3,0,4,0,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(278,p 0x1965931282649cc44d18831a3082),(555,p 0x1965931282649cc44d1883162082),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step3992 : Forces 13 101 6 [3,0,4,0,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 16 [(2,p 0x1964c524aa649cc3cd1883122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step3993 : Forces 13 101 6 [3,0,4,0,0,1,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(61,p 0x19316a32cb261cc65120831e3882),(23,p 0x19316a32caa51cc44f1c831a3082),(107,p 0x19316a32caa51cc44d18831a3082),(23,p 0x19316a32ba649cc44d18831a3082),(209,p 0x19316a32ba241cc44d1883122082),(567,p 0x19316a32aa241cc3cd1483122082),(162,p 0x19316a2a9a241cc3c910830e1882),(446,p 0x19316a2a9a241cc34910830e1882),(162,p 0x64c5a8aa278e730d10840e1882)] ?_
  decide +kernel

theorem step10030 : Forces 13 101 7 [3,0,4,0,0,1,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step10031 : Forces 13 101 7 [3,6,4,0,0,1,0,0,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x194d33c73986922106),(1,p 0x154d33c73986922106)] ?_
  decide +kernel

theorem step10032 : Forces 13 101 7 [3,0,4,6,0,1,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6595d324e622394818a3122082),(714,p 0x65955324e61e314818a3122082),(715,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step10033 : Forces 13 101 7 [3,0,4,0,6,1,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step10034 : Forces 13 101 7 [3,0,4,0,0,1,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step10035 : Forces 13 101 7 [3,0,4,0,0,1,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step10036 : Forces 13 101 7 [3,0,4,0,0,1,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(78,p 0x64c524ca649cc44d1883162882),(1094,p 0x64c524aa649cc3cd1883122082),(156,p 0x64c5249a239cc3c910830e1882),(78,p 0x5ca52499e39cc34910830e1882),(469,p 0xa52899e39cc18a50e1882)] ?_
  decide +kernel

theorem step10037 : Forces 13 101 7 [3,0,4,0,0,1,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(109,p 0x32ca649cc44d1883122082),(157,p 0x32ca641cc3cd1883122082),(421,p 0x32ca241cc3cd1883122082),(157,p 0x329a241cc3cd1083122082),(125,p 0x329a241cc3cd10830e1882),(484,p 0x2a9a241cc3cd10830e1882),(16,p 0x2a9a241cc34910830e1882),(484,p 0x2a8a241cc34910830e1882),(125,p 0xaa278e730d10840e1882)] ?_
  decide +kernel

theorem step3994 : Forces 13 101 6 [3,0,4,0,0,1,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10031⟩, True.intro⟩, step10032⟩, step10033⟩, True.intro⟩, step10034⟩, step10035⟩, step10036⟩, step10037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1394 : Forces 13 101 5 [3,0,4,0,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3987⟩, True.intro⟩, step3988⟩, step3989⟩, True.intro⟩, step3990⟩, step3991⟩, step3992⟩, step3993⟩, step3994⟩, True.intro⟩
  decide +kernel

end Pure13L101
