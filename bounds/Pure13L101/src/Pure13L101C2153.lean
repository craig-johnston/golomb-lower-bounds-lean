import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99455 : Forces 13 101 10 [3,5,0,0,0,1,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165616 : Forces 13 101 11 [3,5,9,0,0,1,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step252932 : Forces 13 101 12 [3,5,9,10,0,1,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step252933 : Forces 13 101 12 [3,5,9,10,11,1,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step252934 : Forces 13 101 12 [3,5,9,10,0,1,11,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c62903146),(834,p 0x193149264a0e21061e3148),(833,p 0x4210)] ?_
  decide +kernel

theorem step348948 : Forces 13 101 13 [3,5,9,10,0,1,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348949 : Forces 13 101 13 [3,5,9,10,12,1,0,11,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348950 : Forces 13 101 13 [3,5,9,10,0,1,12,11,7,0,4,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step348951 : Forces 13 101 13 [3,5,9,10,0,1,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252935 : Forces 13 101 12 [3,5,9,10,0,1,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step348948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348949⟩, True.intro⟩, step348950⟩, True.intro⟩, True.intro⟩, step348951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252936 : Forces 13 101 12 [3,5,9,10,0,1,0,0,7,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165617 : Forces 13 101 11 [3,5,9,10,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252933⟩, True.intro⟩, step252934⟩, step252935⟩, True.intro⟩, step252936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348952 : Forces 13 101 13 [3,5,9,0,10,1,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348953 : Forces 13 101 13 [3,5,9,12,10,1,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step348954 : Forces 13 101 13 [3,5,9,0,10,1,12,0,7,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step403875 : Forces 13 101 14 [3,5,9,0,10,1,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403876 : Forces 13 101 14 [3,5,9,13,10,1,0,12,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403877 : Forces 13 101 14 [3,5,9,0,10,1,13,12,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step403878 : Forces 13 101 14 [3,5,9,0,10,1,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348955 : Forces 13 101 13 [3,5,9,0,10,1,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step403875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403876⟩, True.intro⟩, True.intro⟩, step403877⟩, True.intro⟩, True.intro⟩, step403878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348956 : Forces 13 101 13 [3,5,9,0,10,1,0,0,7,12,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x4cf1ce61a2106),(3333,p 0x133c73982108)] ?_
  decide +kernel

theorem step252937 : Forces 13 101 12 [3,5,9,0,10,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348953⟩, True.intro⟩, True.intro⟩, step348954⟩, step348955⟩, True.intro⟩, step348956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165618 : Forces 13 101 11 [3,5,9,0,10,1,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252937
  decide +kernel

theorem step165619 : Forces 13 101 11 [3,5,9,0,0,1,10,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step165620 : Forces 13 101 11 [3,5,9,0,0,1,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165621 : Forces 13 101 11 [3,5,9,0,0,1,0,0,7,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step99456 : Forces 13 101 10 [3,5,9,0,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step165616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165617⟩, step165618⟩, True.intro⟩, step165619⟩, step165620⟩, True.intro⟩, step165621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165622 : Forces 13 101 11 [3,5,0,9,0,1,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252938 : Forces 13 101 12 [3,5,10,9,0,1,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step252939 : Forces 13 101 12 [3,5,10,9,11,1,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step252940 : Forces 13 101 12 [3,5,10,9,0,1,11,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c62903146),(834,p 0x193149264a0e21061e3148),(833,p 0x4210)] ?_
  decide +kernel

theorem step252941 : Forces 13 101 12 [3,5,10,9,0,1,0,11,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252942 : Forces 13 101 12 [3,5,10,9,0,1,0,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165623 : Forces 13 101 11 [3,5,10,9,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252939⟩, True.intro⟩, step252940⟩, step252941⟩, True.intro⟩, step252942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348957 : Forces 13 101 13 [3,5,0,9,10,1,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step348958 : Forces 13 101 13 [3,5,12,9,10,1,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step432100 : Forces 13 101 15 [3,5,0,9,10,1,12,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step432101 : Forces 13 101 15 [3,5,14,9,10,1,12,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step444502 : Forces 13 101 16 [3,5,0,9,10,1,12,14,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step444503 : Forces 13 101 16 [3,5,15,9,10,1,12,14,7,0,4,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step444504 : Forces 13 101 16 [3,5,0,9,10,1,12,14,7,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step432102 : Forces 13 101 15 [3,5,0,9,10,1,12,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step444502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432103 : Forces 13 101 15 [3,5,0,9,10,1,12,0,7,14,4,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step403879 : Forces 13 101 14 [3,5,0,9,10,1,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432102⟩, True.intro⟩, step432103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348959 : Forces 13 101 13 [3,5,0,9,10,1,12,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step403879
  decide +kernel

theorem step348960 : Forces 13 101 13 [3,5,0,9,10,1,0,12,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step348961 : Forces 13 101 13 [3,5,0,9,10,1,0,0,7,12,4,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step252943 : Forces 13 101 12 [3,5,0,9,10,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348959⟩, step348960⟩, True.intro⟩, step348961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165624 : Forces 13 101 11 [3,5,0,9,10,1,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252943
  decide +kernel

theorem step165625 : Forces 13 101 11 [3,5,0,9,0,1,10,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252944 : Forces 13 101 12 [3,5,0,9,0,1,0,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348962 : Forces 13 101 13 [3,5,11,9,0,1,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348963 : Forces 13 101 13 [3,5,11,9,12,1,0,10,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348964 : Forces 13 101 13 [3,5,11,9,0,1,12,10,7,0,4,2] [] Required := by
  refine priced 10002 [(196,p 0x19314918a41320a40e51862883142),(1373,p 0x1931491e3148)] ?_
  decide +kernel

theorem step348965 : Forces 13 101 13 [3,5,11,9,0,1,0,10,7,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252945 : Forces 13 101 12 [3,5,11,9,0,1,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step348962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348963⟩, True.intro⟩, step348964⟩, True.intro⟩, True.intro⟩, step348965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252946 : Forces 13 101 12 [3,5,0,9,11,1,0,10,7,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834618820c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step252947 : Forces 13 101 12 [3,5,0,9,0,1,11,10,7,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step252948 : Forces 13 101 12 [3,5,0,9,0,1,0,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step165626 : Forces 13 101 11 [3,5,0,9,0,1,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step252944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252945⟩, True.intro⟩, step252946⟩, True.intro⟩, step252947⟩, True.intro⟩, True.intro⟩, step252948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165627 : Forces 13 101 11 [3,5,0,9,0,1,0,0,7,10,4,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99457 : Forces 13 101 10 [3,5,0,9,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step165622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165623⟩, True.intro⟩, step165624⟩, True.intro⟩, step165625⟩, step165626⟩, True.intro⟩, step165627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252949 : Forces 13 101 12 [3,5,0,0,9,1,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348966 : Forces 13 101 13 [3,5,11,0,9,1,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348967 : Forces 13 101 13 [3,5,11,12,9,1,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step432104 : Forces 13 101 15 [3,5,11,0,9,1,12,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444505 : Forces 13 101 16 [3,5,11,14,9,1,12,0,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444506 : Forces 13 101 16 [3,5,11,14,9,1,12,15,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step444507 : Forces 13 101 16 [3,5,11,14,9,1,12,0,7,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step432105 : Forces 13 101 15 [3,5,11,14,9,1,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step444505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444506⟩, True.intro⟩, step444507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444508 : Forces 13 101 16 [3,5,11,0,9,1,12,14,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444509 : Forces 13 101 16 [3,5,11,15,9,1,12,14,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step444510 : Forces 13 101 16 [3,5,11,0,9,1,12,14,7,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step432106 : Forces 13 101 15 [3,5,11,0,9,1,12,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step444508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432107 : Forces 13 101 15 [3,5,11,0,9,1,12,0,7,14,4,2] [] Required := by
  refine priced 4 [(1,p 0x26420e21061a2106)] ?_
  decide +kernel

theorem step403880 : Forces 13 101 14 [3,5,11,0,9,1,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432106⟩, True.intro⟩, step432107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348968 : Forces 13 101 13 [3,5,11,0,9,1,12,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step403880
  decide +kernel

theorem step348969 : Forces 13 101 13 [3,5,11,0,9,1,0,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348970 : Forces 13 101 13 [3,5,11,0,9,1,0,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252950 : Forces 13 101 12 [3,5,11,0,9,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348967⟩, True.intro⟩, True.intro⟩, step348968⟩, step348969⟩, True.intro⟩, step348970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348971 : Forces 13 101 13 [3,5,0,11,9,1,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step348972 : Forces 13 101 13 [3,5,12,11,9,1,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step432108 : Forces 13 101 15 [3,5,0,11,9,1,12,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step432109 : Forces 13 101 15 [3,5,14,11,9,1,12,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step432110 : Forces 13 101 15 [3,5,0,11,9,1,12,14,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step432111 : Forces 13 101 15 [3,5,0,11,9,1,12,0,7,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step403881 : Forces 13 101 14 [3,5,0,11,9,1,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432110⟩, True.intro⟩, step432111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348973 : Forces 13 101 13 [3,5,0,11,9,1,12,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step403881
  decide +kernel

theorem step403882 : Forces 13 101 14 [3,5,0,11,9,1,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403883 : Forces 13 101 14 [3,5,13,11,9,1,0,12,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step403884 : Forces 13 101 14 [3,5,0,11,9,1,13,12,7,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step403885 : Forces 13 101 14 [3,5,0,11,9,1,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348974 : Forces 13 101 13 [3,5,0,11,9,1,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step403882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403884⟩, True.intro⟩, True.intro⟩, step403885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348975 : Forces 13 101 13 [3,5,0,11,9,1,0,0,7,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x1344839839ca24318818c2),(1,p 0x133c739839ca24318818c2),(1,p 0x133c739839ca1c318818c2)] ?_
  decide +kernel

theorem step252951 : Forces 13 101 12 [3,5,0,11,9,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348973⟩, step348974⟩, True.intro⟩, step348975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403886 : Forces 13 101 14 [3,5,0,0,9,1,11,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403887 : Forces 13 101 14 [3,5,13,0,9,1,11,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step432112 : Forces 13 101 15 [3,5,0,13,9,1,11,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step432113 : Forces 13 101 15 [3,5,14,13,9,1,11,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step432114 : Forces 13 101 15 [3,5,0,13,9,1,11,14,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step432115 : Forces 13 101 15 [3,5,0,13,9,1,11,0,7,14,4,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step403888 : Forces 13 101 14 [3,5,0,13,9,1,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432114⟩, True.intro⟩, step432115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432116 : Forces 13 101 15 [3,5,0,0,9,1,11,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444511 : Forces 13 101 16 [3,5,14,0,9,1,11,13,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444512 : Forces 13 101 16 [3,5,14,15,9,1,11,13,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step444513 : Forces 13 101 16 [3,5,14,0,9,1,11,13,7,15,4,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step432117 : Forces 13 101 15 [3,5,14,0,9,1,11,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step444511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432118 : Forces 13 101 15 [3,5,0,14,9,1,11,13,7,0,4,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step432119 : Forces 13 101 15 [3,5,0,0,9,1,11,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step403889 : Forces 13 101 14 [3,5,0,0,9,1,11,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step432116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432117⟩, step432118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403890 : Forces 13 101 14 [3,5,0,0,9,1,11,0,7,13,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d1c318818c2)] ?_
  decide +kernel

theorem step348976 : Forces 13 101 13 [3,5,0,0,9,1,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403887⟩, step403888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403889⟩, True.intro⟩, step403890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252952 : Forces 13 101 12 [3,5,0,0,9,1,11,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step348976
  decide +kernel

theorem step348977 : Forces 13 101 13 [3,5,0,0,9,1,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403891 : Forces 13 101 14 [3,5,12,0,9,1,0,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403892 : Forces 13 101 14 [3,5,12,13,9,1,0,11,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step444514 : Forces 13 101 16 [3,5,12,0,9,1,13,11,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444515 : Forces 13 101 16 [3,5,12,15,9,1,13,11,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step449266 : Forces 13 101 17 [3,5,12,0,9,1,13,11,7,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449267 : Forces 13 101 17 [3,5,12,16,9,1,13,11,7,15,4,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step444516 : Forces 13 101 16 [3,5,12,0,9,1,13,11,7,15,4,2] [] Required := by
  refine splitGap ?_ step449266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432120 : Forces 13 101 15 [3,5,12,0,9,1,13,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step444514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403893 : Forces 13 101 14 [3,5,12,0,9,1,13,11,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step432120
  decide +kernel

theorem step403894 : Forces 13 101 14 [3,5,12,0,9,1,0,11,7,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348978 : Forces 13 101 13 [3,5,12,0,9,1,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step403891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403892⟩, True.intro⟩, True.intro⟩, step403893⟩, True.intro⟩, True.intro⟩, step403894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403895 : Forces 13 101 14 [3,5,0,12,9,1,0,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403896 : Forces 13 101 14 [3,5,13,12,9,1,0,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step403897 : Forces 13 101 14 [3,5,0,12,9,1,13,11,7,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step432121 : Forces 13 101 15 [3,5,0,12,9,1,0,11,7,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432122 : Forces 13 101 15 [3,5,14,12,9,1,0,11,7,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step432123 : Forces 13 101 15 [3,5,0,12,9,1,14,11,7,13,4,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step403898 : Forces 13 101 14 [3,5,0,12,9,1,0,11,7,13,4,2] [] Required := by
  refine splitGap ?_ step432121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348979 : Forces 13 101 13 [3,5,0,12,9,1,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step403895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403897⟩, True.intro⟩, True.intro⟩, step403898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432124 : Forces 13 101 15 [3,5,0,0,9,1,12,11,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step432125 : Forces 13 101 15 [3,5,14,0,9,1,12,11,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step432126 : Forces 13 101 15 [3,5,0,14,9,1,12,11,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step432127 : Forces 13 101 15 [3,5,0,0,9,1,12,11,7,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step403899 : Forces 13 101 14 [3,5,0,0,9,1,12,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step432124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432125⟩, step432126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348980 : Forces 13 101 13 [3,5,0,0,9,1,12,11,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step403899
  decide +kernel

theorem step348981 : Forces 13 101 13 [3,5,0,0,9,1,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252953 : Forces 13 101 12 [3,5,0,0,9,1,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step348977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348978⟩, step348979⟩, True.intro⟩, True.intro⟩, step348980⟩, True.intro⟩, True.intro⟩, step348981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252954 : Forces 13 101 12 [3,5,0,0,9,1,0,0,7,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4d120e60e728d24318818c2),(1,p 0x4cf1ce60e728d24318818c2),(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step165628 : Forces 13 101 11 [3,5,0,0,9,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252950⟩, step252951⟩, True.intro⟩, True.intro⟩, step252952⟩, step252953⟩, True.intro⟩, step252954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99458 : Forces 13 101 10 [3,5,0,0,9,1,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165628
  decide +kernel

theorem step252955 : Forces 13 101 12 [3,5,0,0,0,1,9,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step348982 : Forces 13 101 13 [3,5,11,0,0,1,9,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step348983 : Forces 13 101 13 [3,5,11,12,0,1,9,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step432128 : Forces 13 101 15 [3,5,11,0,12,1,9,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444517 : Forces 13 101 16 [3,5,11,14,12,1,9,0,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444518 : Forces 13 101 16 [3,5,11,14,12,1,9,15,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step444519 : Forces 13 101 16 [3,5,11,14,12,1,9,0,7,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step432129 : Forces 13 101 15 [3,5,11,14,12,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step444517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444518⟩, True.intro⟩, step444519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444520 : Forces 13 101 16 [3,5,11,0,12,1,9,14,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444521 : Forces 13 101 16 [3,5,11,15,12,1,9,14,7,0,4,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step444522 : Forces 13 101 16 [3,5,11,0,12,1,9,14,7,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step432130 : Forces 13 101 15 [3,5,11,0,12,1,9,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step444520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432131 : Forces 13 101 15 [3,5,11,0,12,1,9,0,7,14,4,2] [] Required := by
  refine priced 4 [(1,p 0x26420e21061a2106)] ?_
  decide +kernel

theorem step403900 : Forces 13 101 14 [3,5,11,0,12,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432130⟩, True.intro⟩, step432131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348984 : Forces 13 101 13 [3,5,11,0,12,1,9,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step403900
  decide +kernel

theorem step348985 : Forces 13 101 13 [3,5,11,0,0,1,9,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348986 : Forces 13 101 13 [3,5,11,0,0,1,9,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252956 : Forces 13 101 12 [3,5,11,0,0,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348983⟩, step348984⟩, True.intro⟩, True.intro⟩, step348985⟩, True.intro⟩, step348986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252957 : Forces 13 101 12 [3,5,0,11,0,1,9,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step403901 : Forces 13 101 14 [3,5,0,0,11,1,9,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403902 : Forces 13 101 14 [3,5,13,0,11,1,9,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step432132 : Forces 13 101 15 [3,5,0,13,11,1,9,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step444523 : Forces 13 101 16 [3,5,14,13,11,1,9,0,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444524 : Forces 13 101 16 [3,5,14,13,11,1,9,15,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step444525 : Forces 13 101 16 [3,5,14,13,11,1,9,0,7,15,4,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step432133 : Forces 13 101 15 [3,5,14,13,11,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step444523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444524⟩, True.intro⟩, step444525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432134 : Forces 13 101 15 [3,5,0,13,11,1,9,14,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step432135 : Forces 13 101 15 [3,5,0,13,11,1,9,0,7,14,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step403903 : Forces 13 101 14 [3,5,0,13,11,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step432132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432134⟩, True.intro⟩, step432135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403904 : Forces 13 101 14 [3,5,0,0,11,1,9,13,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a40f24418820c2)] ?_
  decide +kernel

theorem step403905 : Forces 13 101 14 [3,5,0,0,11,1,9,0,7,13,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d1c318818c2)] ?_
  decide +kernel

theorem step348987 : Forces 13 101 13 [3,5,0,0,11,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403902⟩, step403903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403904⟩, True.intro⟩, step403905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252958 : Forces 13 101 12 [3,5,0,0,11,1,9,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348987
  decide +kernel

theorem step252959 : Forces 13 101 12 [3,5,0,0,0,1,9,11,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step252960 : Forces 13 101 12 [3,5,0,0,0,1,9,0,7,11,4,2] [] Required := by
  refine priced 25 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(2,p 0x4c841c420c3cd24318818c2)] ?_
  decide +kernel

theorem step165629 : Forces 13 101 11 [3,5,0,0,0,1,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252956⟩, step252957⟩, step252958⟩, True.intro⟩, True.intro⟩, step252959⟩, True.intro⟩, step252960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99459 : Forces 13 101 10 [3,5,0,0,0,1,9,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step165629
  decide +kernel

theorem step165630 : Forces 13 101 11 [3,5,0,0,0,1,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step252961 : Forces 13 101 12 [3,5,10,0,0,1,0,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step348988 : Forces 13 101 13 [3,5,10,11,0,1,0,9,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348989 : Forces 13 101 13 [3,5,10,11,12,1,0,9,7,0,4,2] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520a94730939439c8),(667,p 0x64c52462904c939841ca),(333,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step348990 : Forces 13 101 13 [3,5,10,11,0,1,12,9,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step348991 : Forces 13 101 13 [3,5,10,11,0,1,0,9,7,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252962 : Forces 13 101 12 [3,5,10,11,0,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step348988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348989⟩, True.intro⟩, step348990⟩, True.intro⟩, True.intro⟩, step348991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403906 : Forces 13 101 14 [3,5,10,0,11,1,0,9,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403907 : Forces 13 101 14 [3,5,10,13,11,1,0,9,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403908 : Forces 13 101 14 [3,5,10,0,11,1,13,9,7,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step403909 : Forces 13 101 14 [3,5,10,0,11,1,0,9,7,13,4,2] [] Required := by
  refine priced 9 [(1,p 0x992730739468c41842082102),(1,p 0x3c73982108)] ?_
  decide +kernel

theorem step348992 : Forces 13 101 13 [3,5,10,0,11,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step403906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403907⟩, True.intro⟩, True.intro⟩, step403908⟩, True.intro⟩, True.intro⟩, step403909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252963 : Forces 13 101 12 [3,5,10,0,11,1,0,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348992
  decide +kernel

theorem step252964 : Forces 13 101 12 [3,5,10,0,0,1,11,9,7,0,4,2] [] Required := by
  refine priced 9999 [(769,p 0x32629229482268841842082102),(769,p 0x1931491e68841842082102),(770,p 0x1a2108)] ?_
  decide +kernel

theorem step252965 : Forces 13 101 12 [3,5,10,0,0,1,0,9,7,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165631 : Forces 13 101 11 [3,5,10,0,0,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step252961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252962⟩, step252963⟩, True.intro⟩, step252964⟩, True.intro⟩, True.intro⟩, step252965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252966 : Forces 13 101 12 [3,5,0,10,0,1,0,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252967 : Forces 13 101 12 [3,5,11,10,0,1,0,9,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step252968 : Forces 13 101 12 [3,5,0,10,11,1,0,9,7,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834618820c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step252969 : Forces 13 101 12 [3,5,0,10,0,1,11,9,7,0,4,2] [] Required := by
  refine priced 10005 [(50,p 0xc98a48c520628e31462a494844718838c2),(148,p 0xc98a48c520628e314626494844718838c2),(50,p 0xc98a48c520628e314626494834618830c2),(1039,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step252970 : Forces 13 101 12 [3,5,0,10,0,1,0,9,7,11,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165632 : Forces 13 101 11 [3,5,0,10,0,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step252966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252967⟩, True.intro⟩, step252968⟩, True.intro⟩, step252969⟩, True.intro⟩, True.intro⟩, step252970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348993 : Forces 13 101 13 [3,5,0,0,10,1,0,9,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403910 : Forces 13 101 14 [3,5,12,0,10,1,0,9,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403911 : Forces 13 101 14 [3,5,12,13,10,1,0,9,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step444526 : Forces 13 101 16 [3,5,12,0,10,1,13,9,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444527 : Forces 13 101 16 [3,5,12,15,10,1,13,9,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c5246290)] ?_
  decide +kernel

theorem step444528 : Forces 13 101 16 [3,5,12,0,10,1,13,9,7,15,4,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step432136 : Forces 13 101 15 [3,5,12,0,10,1,13,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step444526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403912 : Forces 13 101 14 [3,5,12,0,10,1,13,9,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step432136
  decide +kernel

theorem step403913 : Forces 13 101 14 [3,5,12,0,10,1,0,9,7,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348994 : Forces 13 101 13 [3,5,12,0,10,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step403910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403911⟩, True.intro⟩, True.intro⟩, step403912⟩, True.intro⟩, True.intro⟩, step403913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348995 : Forces 13 101 13 [3,5,0,12,10,1,0,9,7,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step348996 : Forces 13 101 13 [3,5,0,0,10,1,12,9,7,0,4,2] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step348997 : Forces 13 101 13 [3,5,0,0,10,1,0,9,7,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step252971 : Forces 13 101 12 [3,5,0,0,10,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step348993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348994⟩, step348995⟩, True.intro⟩, True.intro⟩, step348996⟩, True.intro⟩, True.intro⟩, step348997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165633 : Forces 13 101 11 [3,5,0,0,10,1,0,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252971
  decide +kernel

theorem step165634 : Forces 13 101 11 [3,5,0,0,0,1,10,9,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step165635 : Forces 13 101 11 [3,5,0,0,0,1,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step99460 : Forces 13 101 10 [3,5,0,0,0,1,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step165630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165631⟩, step165632⟩, step165633⟩, True.intro⟩, step165634⟩, True.intro⟩, True.intro⟩, step165635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99461 : Forces 13 101 10 [3,5,0,0,0,1,0,0,7,9,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48806 : Forces 13 101 9 [3,5,0,0,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step99455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99456⟩, step99457⟩, step99458⟩, True.intro⟩, step99459⟩, step99460⟩, True.intro⟩, step99461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21431 : Forces 13 101 8 [3,5,0,0,0,1,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48806
  decide +kernel

theorem step21432 : Forces 13 101 8 [3,5,0,0,0,1,0,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x32aa241cc3cd24418820c2),(1428,p 0x4d13c739869218c6),(1429,p 0x4210)] ?_
  decide +kernel

end Pure13L101
