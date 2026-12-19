import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4675 : Forces 13 101 7 [1,0,0,2,0,4,0,5,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step4676 : Forces 13 101 7 [1,6,0,2,0,4,0,5,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941528e622414834518828c2),(1,p 0xcb2a94941120e61a314824418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step4677 : Forces 13 101 7 [1,0,6,2,0,4,0,5,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98941528e622414818a31a3082),(302,p 0xcb2c98941528e622394818a3122082),(60,p 0x65964c4a0992730f18a4122082),(482,p 0x6595494a0890730d18a4122082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4678 : Forces 13 101 7 [1,0,0,2,6,4,0,5,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98941528e610728839069a3082),(302,p 0xcb2c98941528e61072873906922082),(60,p 0x65964c4a099273073944922082),(482,p 0x32caa4a504483984922082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4679 : Forces 13 101 7 [1,0,0,2,0,4,6,5,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98940a49c524c44829069a3082),(302,p 0xcb2c98940a49c524c4472906922082),(60,p 0xcb2c98940949c4a4c3c62904922082),(482,p 0x32caa4a503462904922082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4680 : Forces 13 101 7 [1,0,0,2,0,4,0,5,6,0,0,3] [] Required := by
  refine priced 10003 [(769,p 0xcb2629231482a49cc4472906962882),(193,p 0xcb2629231482649cc3462904922082),(192,p 0x65729492649cc3462904922082),(769,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4681 : Forces 13 101 7 [1,0,0,2,0,4,0,5,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11450 : Forces 13 101 8 [1,0,0,2,0,4,0,5,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step108047 : Forces 13 101 11 [1,7,0,2,0,4,0,5,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108048 : Forces 13 101 11 [1,7,10,2,0,4,0,5,0,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step108049 : Forces 13 101 11 [1,7,0,2,10,4,0,5,0,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step174451 : Forces 13 101 12 [1,7,0,2,0,4,10,5,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174452 : Forces 13 101 12 [1,7,11,2,0,4,10,5,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step174453 : Forces 13 101 12 [1,7,0,2,11,4,10,5,0,0,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step174454 : Forces 13 101 12 [1,7,0,2,0,4,10,5,11,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step262617 : Forces 13 101 13 [1,7,0,2,0,4,10,5,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262618 : Forces 13 101 13 [1,7,12,2,0,4,10,5,0,11,6,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step262619 : Forces 13 101 13 [1,7,0,2,12,4,10,5,0,11,6,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262620 : Forces 13 101 13 [1,7,0,2,0,4,10,5,12,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step174455 : Forces 13 101 12 [1,7,0,2,0,4,10,5,0,11,6,3] [] Required := by
  refine splitGap ?_ step262617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262618⟩, True.intro⟩, step262619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108050 : Forces 13 101 11 [1,7,0,2,0,4,10,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step174451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174452⟩, True.intro⟩, step174453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174454⟩, step174455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108051 : Forces 13 101 11 [1,7,0,2,0,4,0,5,10,0,6,3] [] Required := by
  refine priced 33 [(2,p 0x19314918a41524e622414834518828c2),(1,p 0x19314916a41324e61a31482c418820c2),(1,p 0xc96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step174456 : Forces 13 101 12 [1,7,0,2,0,4,0,5,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174457 : Forces 13 101 12 [1,7,11,2,0,4,0,5,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step174458 : Forces 13 101 12 [1,7,0,2,11,4,0,5,0,10,6,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step174459 : Forces 13 101 12 [1,7,0,2,0,4,11,5,0,10,6,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step174460 : Forces 13 101 12 [1,7,0,2,0,4,0,5,11,10,6,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step108052 : Forces 13 101 11 [1,7,0,2,0,4,0,5,0,10,6,3] [] Required := by
  refine splitGap ?_ step174456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174457⟩, True.intro⟩, step174458⟩, True.intro⟩, step174459⟩, True.intro⟩, step174460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56142 : Forces 13 101 10 [1,7,0,2,0,4,0,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step108047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108048⟩, True.intro⟩, step108049⟩, True.intro⟩, step108050⟩, True.intro⟩, step108051⟩, step108052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25368 : Forces 13 101 9 [1,7,0,2,0,4,0,5,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56142
  decide +kernel

theorem step11451 : Forces 13 101 8 [1,7,0,2,0,4,0,5,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step25368
  decide +kernel

theorem step11452 : Forces 13 101 8 [1,0,7,2,0,4,0,5,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11453 : Forces 13 101 8 [1,0,0,2,7,4,0,5,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11454 : Forces 13 101 8 [1,0,0,2,0,4,7,5,0,0,6,3] [] Required := by
  refine priced 9996 [(224,p 0x32c98940c49c624c4c92908a24082),(298,p 0x32c98940c49c624c4c829089a3082),(896,p 0x5c94a448a1082),(373,p 0x294a0a1082)] ?_
  decide +kernel

theorem step11455 : Forces 13 101 8 [1,0,0,2,0,4,0,5,7,0,6,3] [] Required := by
  refine priced 10006 [(85,p 0x32629231483261cc4c92909a24082),(593,p 0x32629231482649cc4472905962882),(424,p 0x3262922d482649cc3462905922082),(42,p 0x48a1082)] ?_
  decide +kernel

theorem step25369 : Forces 13 101 9 [1,0,0,2,0,4,0,5,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step25370 : Forces 13 101 9 [1,8,0,2,0,4,0,5,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25371 : Forces 13 101 9 [1,0,8,2,0,4,0,5,0,7,6,3] [] Required := by
  refine priced 9999 [(163,p 0xc98941930e626414820a31a3082),(338,p 0xc98941324e61e314818a3122082),(351,p 0xb92941320e61a314818a3122082),(689,p 0xa92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step25372 : Forces 13 101 9 [1,0,0,2,8,4,0,5,0,7,6,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step25373 : Forces 13 101 9 [1,0,0,2,0,4,8,5,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25374 : Forces 13 101 9 [1,0,0,2,0,4,0,5,8,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step11456 : Forces 13 101 8 [1,0,0,2,0,4,0,5,0,7,6,3] [] Required := by
  refine splitGap ?_ step25369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25370⟩, step25371⟩, True.intro⟩, step25372⟩, True.intro⟩, step25373⟩, True.intro⟩, step25374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4682 : Forces 13 101 7 [1,0,0,2,0,4,0,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step11450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11451⟩, step11452⟩, True.intro⟩, step11453⟩, True.intro⟩, step11454⟩, True.intro⟩, step11455⟩, step11456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1681 : Forces 13 101 6 [1,0,0,2,0,4,0,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step4675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4676⟩, step4677⟩, True.intro⟩, step4678⟩, True.intro⟩, step4679⟩, True.intro⟩, step4680⟩, step4681⟩, step4682⟩, True.intro⟩
  decide +kernel

theorem step1682 : Forces 13 101 6 [1,0,0,2,0,4,0,0,5,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x1964c524caa49cc3c72906962882),(152,p 0x1964c524ca649cc3c72905962882),(151,p 0x1964c524ba649cc3c72905962882),(152,p 0x1964c524ba649cc3c72905922082),(454,p 0x1964c524aa649cc3c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4683 : Forces 13 101 7 [1,0,0,2,0,4,0,0,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step4684 : Forces 13 101 7 [1,6,0,2,0,4,0,0,0,5,0,3] [] Required := by
  refine priced 10003 [(152,p 0xc98b51965528e622414834618830c2),(303,p 0xc98b51955320e61e394824418820c2),(757,p 0xc98b51955120e61e394824418820c2),(303,p 0xc98b51755120e61e314824418820c2),(909,p 0xb5ac4210)] ?_
  decide +kernel

theorem step4685 : Forces 13 101 7 [1,0,6,2,0,4,0,0,0,5,0,3] [] Required := by
  refine priced 10003 [(198,p 0xc98b5196592ce622414820a31a3082),(39,p 0xc98b51965724e61e39481ca3162882),(237,p 0xc98b5195d520e61e314818a3162882),(40,p 0xc98b5195d320e61e314818a3122082),(277,p 0xc98b5194d320e61e314814a3122082),(39,p 0xc98b5194d320e61a314814a3122082),(296,p 0xc98b5154d120e61a294814a3122082),(317,p 0x64c5a8aa6890730d14a4122082)] ?_
  decide +kernel

theorem step4686 : Forces 13 101 7 [1,0,0,2,6,4,0,0,0,5,0,3] [] Required := by
  refine priced 10001 [(364,p 0xc98b51965324e610728839079a3082),(181,p 0xc98b51965324e61072873905962882),(364,p 0xc98b51955320e61072873905962882),(182,p 0xc98b5174511ce60e728739048a1082),(364,p 0x3262d45d11ce70a1082),(181,p 0x3262d45511ce70a1082)] ?_
  decide +kernel

theorem step4687 : Forces 13 101 7 [1,0,0,2,0,4,6,0,0,5,0,3] [] Required := by
  refine priced 10001 [(164,p 0xc98b51964c41c5a0c44829079a3082),(656,p 0xc98b51954941c420c3c72904922082),(328,p 0xc98b5194c941c420c3c72904922082),(327,p 0xc98b5154c841c420c3c62904922082),(246,p 0xc96b51121070a1082)] ?_
  decide +kernel

theorem step4688 : Forces 13 101 7 [1,0,0,2,0,4,0,6,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4689 : Forces 13 101 7 [1,0,0,2,0,4,0,0,6,5,0,3] [] Required := by
  refine priced 5001 [(204,p 0xc98b50c5a4caa49cc3c72906962882),(31,p 0xc98b50c5a4caa49cc3c72905922082),(204,p 0xc98b50c5a4ba641cc3c72905922082),(94,p 0xc98b50c5a4aa641cc3c62904922082),(94,p 0xc98b50c5a49a641cc3c62904922082),(94,p 0xc98b50c5a499e39cc34629048a1082)] ?_
  decide +kernel

theorem step11457 : Forces 13 101 8 [1,0,0,2,0,4,0,0,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step11458 : Forces 13 101 8 [1,7,0,2,0,4,0,0,0,5,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step11459 : Forces 13 101 8 [1,0,7,2,0,4,0,0,0,5,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11460 : Forces 13 101 8 [1,0,0,2,7,4,0,0,0,5,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11461 : Forces 13 101 8 [1,0,0,2,0,4,7,0,0,5,6,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step25375 : Forces 13 101 9 [1,0,0,2,0,4,0,7,0,5,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step25376 : Forces 13 101 9 [1,8,0,2,0,4,0,7,0,5,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25377 : Forces 13 101 9 [1,0,8,2,0,4,0,7,0,5,6,3] [] Required := by
  refine priced 9999 [(163,p 0xc98941930e626414820a31a3082),(338,p 0xc98941324e61e314818a3122082),(351,p 0xb92941320e61a314818a3122082),(689,p 0xa92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step25378 : Forces 13 101 9 [1,0,0,2,8,4,0,7,0,5,6,3] [] Required := by
  refine collision 3 6 9 12 14 ?_
  decide +kernel

theorem step25379 : Forces 13 101 9 [1,0,0,2,0,4,8,7,0,5,6,3] [] Required := by
  refine priced 10002 [(714,p 0xc98940a49c4a4c4482906922082),(715,p 0x2a4a503462904922082)] ?_
  decide +kernel

theorem step25380 : Forces 13 101 9 [1,0,0,2,0,4,0,7,8,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step11462 : Forces 13 101 8 [1,0,0,2,0,4,0,7,0,5,6,3] [] Required := by
  refine splitGap ?_ step25375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25376⟩, step25377⟩, True.intro⟩, step25378⟩, True.intro⟩, step25379⟩, True.intro⟩, step25380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11463 : Forces 13 101 8 [1,0,0,2,0,4,0,0,7,5,6,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step4690 : Forces 13 101 7 [1,0,0,2,0,4,0,0,0,5,6,3] [] Required := by
  refine splitGap ?_ step11457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11458⟩, step11459⟩, True.intro⟩, step11460⟩, True.intro⟩, step11461⟩, step11462⟩, step11463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1683 : Forces 13 101 6 [1,0,0,2,0,4,0,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step4683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4684⟩, step4685⟩, True.intro⟩, step4686⟩, True.intro⟩, step4687⟩, step4688⟩, step4689⟩, True.intro⟩, step4690⟩, True.intro⟩
  decide +kernel

end Pure13L101
