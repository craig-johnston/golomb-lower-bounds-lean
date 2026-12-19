import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3995 : Forces 13 101 6 [3,0,0,4,0,1,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step10038 : Forces 13 101 7 [3,5,0,4,0,1,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step10039 : Forces 13 101 7 [3,5,6,4,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10040 : Forces 13 101 7 [3,5,0,4,6,1,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0xcb2cb2b96730839441c834618830c2),(209,p 0xcb2cb2992730839441c834618830c2),(833,p 0x6596534c839839ca24418820c2),(139,p 0x64c5284210),(278,p 0xc5ac4210)] ?_
  decide +kernel

theorem step10041 : Forces 13 101 7 [3,5,0,4,0,1,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step10042 : Forces 13 101 7 [3,5,0,4,0,1,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2c98941528e622414834618820c2),(208,p 0xcb2c94941120e61a314824418820c2),(417,p 0xcb2a92941120e61a314824418820c2),(2083,p 0x5ad6)] ?_
  decide +kernel

theorem step10043 : Forces 13 101 7 [3,5,0,4,0,1,0,0,6,0,0,2] [] Required := by
  refine priced 9997 [(102,p 0xcb2629265528e626414834618830c2),(204,p 0xcb2629265528e622394834618830c2),(102,p 0xcb2629265528e622394834618820c2),(204,p 0xcb2629265324e61e394834418820c2),(612,p 0xcb262924d320e61e314824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step10044 : Forces 13 101 7 [3,5,0,4,0,1,0,0,0,6,0,2] [] Required := by
  refine priced 9998 [(208,p 0xc98b51965528e622414834618830c2),(209,p 0xc98b51955324e61e394824418820c2),(625,p 0xc98b51955120e61e394824418820c2),(208,p 0xc98b51955120e61e314824418820c2),(208,p 0xc98b51555120e61e314824418820c2),(625,p 0xc5ac4210)] ?_
  decide +kernel

theorem step10045 : Forces 13 101 7 [3,5,0,4,0,1,0,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3996 : Forces 13 101 6 [3,5,0,4,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step10038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10039⟩, True.intro⟩, step10040⟩, True.intro⟩, step10041⟩, step10042⟩, step10043⟩, step10044⟩, step10045⟩, True.intro⟩
  decide +kernel

theorem step3997 : Forces 13 101 6 [3,0,5,4,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3998 : Forces 13 101 6 [3,0,0,4,5,1,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step3999 : Forces 13 101 6 [3,0,0,4,0,1,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step4000 : Forces 13 101 6 [3,0,0,4,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10004 [(97,p 0x1965931282e51cc44829069a3082),(388,p 0x1965931282e51cc44829069a2882),(98,p 0x1965931282a49cc44829069a2882),(145,p 0x196592d282649cc3462904922082),(437,p 0x1965525282241cc3462904922082),(291,p 0x19294a0a1082),(583,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4001 : Forces 13 101 6 [3,0,0,4,0,1,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4002 : Forces 13 101 6 [3,0,0,4,0,1,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(59,p 0x19316a32caa51cc44829069a3082),(119,p 0x19316a32caa51cc4482906962082),(59,p 0x19316a32caa49cc4482906962082),(236,p 0x19316a32ba641cc3c72905922082),(770,p 0x19316a32aa241cc3c72904922082),(236,p 0x19316a2a9a241cc3462904922082),(355,p 0x62d621080a1082),(178,p 0xb5ac4210)] ?_
  decide +kernel

theorem step10046 : Forces 13 101 7 [3,0,0,4,0,1,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step48781 : Forces 13 101 9 [3,6,0,4,0,1,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48782 : Forces 13 101 9 [3,6,8,4,0,1,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48783 : Forces 13 101 9 [3,6,0,4,8,1,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step48784 : Forces 13 101 9 [3,6,0,4,0,1,8,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step165524 : Forces 13 101 11 [3,6,0,4,0,1,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165525 : Forces 13 101 11 [3,6,10,4,0,1,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0a94731120a40c51862883142),(334,p 0x32a94941324e61a3148),(666,p 0x32a94941120e61a3148),(334,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165526 : Forces 13 101 11 [3,6,0,4,10,1,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348838 : Forces 13 101 13 [3,6,0,4,0,1,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348839 : Forces 13 101 13 [3,6,12,4,0,1,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step348840 : Forces 13 101 13 [3,6,0,4,12,1,10,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step348841 : Forces 13 101 13 [3,6,0,4,0,1,10,8,12,0,5,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x1931491e394824418820c2),(556,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step348842 : Forces 13 101 13 [3,6,0,4,0,1,10,8,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step252816 : Forces 13 101 12 [3,6,0,4,0,1,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step348838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348839⟩, True.intro⟩, step348840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348841⟩, step348842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165527 : Forces 13 101 11 [3,6,0,4,0,1,10,8,0,0,5,2] [] Required := by
  refine advance 5 7 ?_ step252816
  decide +kernel

theorem step165528 : Forces 13 101 11 [3,6,0,4,0,1,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252817 : Forces 13 101 12 [3,6,0,4,0,1,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252818 : Forces 13 101 12 [3,6,11,4,0,1,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252819 : Forces 13 101 12 [3,6,0,4,11,1,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step403774 : Forces 13 101 14 [3,6,0,4,0,1,11,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403775 : Forces 13 101 14 [3,6,13,4,0,1,11,8,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step403776 : Forces 13 101 14 [3,6,0,4,13,1,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step403777 : Forces 13 101 14 [3,6,0,4,0,1,11,8,13,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step348843 : Forces 13 101 13 [3,6,0,4,0,1,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step403774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403775⟩, True.intro⟩, step403776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252820 : Forces 13 101 12 [3,6,0,4,0,1,11,8,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step348843
  decide +kernel

theorem step252821 : Forces 13 101 12 [3,6,0,4,0,1,0,8,11,10,5,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165529 : Forces 13 101 11 [3,6,0,4,0,1,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step252817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252818⟩, True.intro⟩, step252819⟩, True.intro⟩, step252820⟩, True.intro⟩, step252821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99428 : Forces 13 101 10 [3,6,0,4,0,1,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step165524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165525⟩, True.intro⟩, step165526⟩, True.intro⟩, step165527⟩, True.intro⟩, step165528⟩, step165529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48785 : Forces 13 101 9 [3,6,0,4,0,1,0,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step99428
  decide +kernel

theorem step48786 : Forces 13 101 9 [3,6,0,4,0,1,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48787 : Forces 13 101 9 [3,6,0,4,0,1,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step21415 : Forces 13 101 8 [3,6,0,4,0,1,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48782⟩, True.intro⟩, step48783⟩, True.intro⟩, step48784⟩, step48785⟩, step48786⟩, step48787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10047 : Forces 13 101 7 [3,6,0,4,0,1,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21415
  decide +kernel

theorem step10048 : Forces 13 101 7 [3,0,6,4,0,1,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6595d324e622394818a3122082),(714,p 0x65955324e61e314818a3122082),(715,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step10049 : Forces 13 101 7 [3,0,0,4,6,1,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step10050 : Forces 13 101 7 [3,0,0,4,0,1,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step10051 : Forces 13 101 7 [3,0,0,4,0,1,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc4482906922082),(555,p 0x65931282649cc4472906922082),(556,p 0x65525282241cc3462904922082),(278,p 0x294a0a1082),(1111,p 0x1084)] ?_
  decide +kernel

theorem step10052 : Forces 13 101 7 [3,0,0,4,0,1,0,0,6,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step10053 : Forces 13 101 7 [3,0,0,4,0,1,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(345,p 0x32ca649cc4472906922082),(1034,p 0x32aa241cc3c62904922082),(345,p 0x268a241cc3c629048e1082),(345,p 0x21080a1082)] ?_
  decide +kernel

theorem step4003 : Forces 13 101 6 [3,0,0,4,0,1,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10047⟩, step10048⟩, True.intro⟩, step10049⟩, True.intro⟩, step10050⟩, step10051⟩, step10052⟩, step10053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1395 : Forces 13 101 5 [3,0,0,4,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3996⟩, step3997⟩, True.intro⟩, step3998⟩, True.intro⟩, step3999⟩, step4000⟩, step4001⟩, step4002⟩, step4003⟩, True.intro⟩
  decide +kernel

theorem step1396 : Forces 13 101 5 [3,0,0,0,4,1,0,0,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2ca649cc24e51e69a3082),(1,p 0x32cb29a241cc1ce51a48e1882),(1,p 0x32caa9a241cc1ce51a38e1882),(1,p 0x6554c842038a1082)] ?_
  decide +kernel

theorem step1397 : Forces 13 101 5 [3,0,0,0,0,1,4,0,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x32cb2992838941889e4922082),(463,p 0x32cb2992838841879a4922082),(92,p 0x32cae990838841879a4922082),(93,p 0x32cae990838841879a48e1882),(92,p 0x32caa990838841879a48e1882),(278,p 0x32caa990838841879248e1882),(93,p 0x32caa890838841879248e1882)] ?_
  decide +kernel

end Pure13L101
