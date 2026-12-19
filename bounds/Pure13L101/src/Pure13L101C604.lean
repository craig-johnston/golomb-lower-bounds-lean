import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29949 : Forces 13 101 9 [1,0,7,0,0,3,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step117516 : Forces 13 101 11 [1,8,7,0,0,3,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step187395 : Forces 13 101 12 [1,8,7,10,0,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step187396 : Forces 13 101 12 [1,8,7,10,11,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187397 : Forces 13 101 12 [1,8,7,10,0,3,11,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step187398 : Forces 13 101 12 [1,8,7,10,0,3,0,5,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187399 : Forces 13 101 12 [1,8,7,10,0,3,0,5,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step117517 : Forces 13 101 11 [1,8,7,10,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187396⟩, True.intro⟩, step187397⟩, True.intro⟩, step187398⟩, step187399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187400 : Forces 13 101 12 [1,8,7,0,10,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187401 : Forces 13 101 12 [1,8,7,11,10,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187402 : Forces 13 101 12 [1,8,7,0,10,3,11,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step187403 : Forces 13 101 12 [1,8,7,0,10,3,0,5,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187404 : Forces 13 101 12 [1,8,7,0,10,3,0,5,0,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117518 : Forces 13 101 11 [1,8,7,0,10,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187401⟩, True.intro⟩, True.intro⟩, step187402⟩, True.intro⟩, step187403⟩, step187404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117519 : Forces 13 101 11 [1,8,7,0,0,3,10,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step117520 : Forces 13 101 11 [1,8,7,0,0,3,0,5,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step117521 : Forces 13 101 11 [1,8,7,0,0,3,0,5,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63650 : Forces 13 101 10 [1,8,7,0,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117517⟩, step117518⟩, True.intro⟩, step117519⟩, True.intro⟩, step117520⟩, step117521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29950 : Forces 13 101 9 [1,8,7,0,0,3,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63650
  decide +kernel

theorem step63651 : Forces 13 101 10 [1,0,7,8,0,3,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step63652 : Forces 13 101 10 [1,9,7,8,0,3,0,5,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x6592d282649cc3c62903146),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step63653 : Forces 13 101 10 [1,0,7,8,9,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63654 : Forces 13 101 10 [1,0,7,8,0,3,9,5,0,0,2,4] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e312626414820a31a3082),(454,p 0x32a92940d14a40e1882),(455,p 0xca64a5018a50e1882)] ?_
  decide +kernel

theorem step63655 : Forces 13 101 10 [1,0,7,8,0,3,0,5,9,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314818a3122082)] ?_
  decide +kernel

theorem step63656 : Forces 13 101 10 [1,0,7,8,0,3,0,5,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step29951 : Forces 13 101 9 [1,0,7,8,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63652⟩, True.intro⟩, True.intro⟩, step63653⟩, True.intro⟩, step63654⟩, True.intro⟩, step63655⟩, step63656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63657 : Forces 13 101 10 [1,0,7,0,8,3,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275508 : Forces 13 101 13 [1,9,7,0,8,3,0,5,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275509 : Forces 13 101 13 [1,9,7,12,8,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step275510 : Forces 13 101 13 [1,9,7,0,8,3,12,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step275511 : Forces 13 101 13 [1,9,7,0,8,3,0,5,12,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step361240 : Forces 13 101 14 [1,9,7,0,8,3,0,5,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361241 : Forces 13 101 14 [1,9,7,13,8,3,0,5,0,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step361242 : Forces 13 101 14 [1,9,7,0,8,3,13,5,0,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step361243 : Forces 13 101 14 [1,9,7,0,8,3,0,5,13,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step275512 : Forces 13 101 13 [1,9,7,0,8,3,0,5,0,12,2,4] [] Required := by
  refine splitGap ?_ step361240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361241⟩, True.intro⟩, True.intro⟩, step361242⟩, True.intro⟩, step361243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187405 : Forces 13 101 12 [1,9,7,0,8,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step275508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275509⟩, True.intro⟩, True.intro⟩, step275510⟩, True.intro⟩, step275511⟩, step275512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117522 : Forces 13 101 11 [1,9,7,0,8,3,0,5,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step187405
  decide +kernel

theorem step63658 : Forces 13 101 10 [1,9,7,0,8,3,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117522
  decide +kernel

theorem step63659 : Forces 13 101 10 [1,0,7,9,8,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63660 : Forces 13 101 10 [1,0,7,0,8,3,9,5,0,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x1964c4a04a4e252612928f1c831a3082),(1,p 0x659252812938d18830e1882),(5,p 0x32b92940d10830e1882),(3,p 0x25290a1082)] ?_
  decide +kernel

theorem step63661 : Forces 13 101 10 [1,0,7,0,8,3,0,5,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63662 : Forces 13 101 10 [1,0,7,0,8,3,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29952 : Forces 13 101 9 [1,0,7,0,8,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63658⟩, True.intro⟩, step63659⟩, True.intro⟩, True.intro⟩, step63660⟩, True.intro⟩, step63661⟩, step63662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29953 : Forces 13 101 9 [1,0,7,0,0,3,8,5,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29954 : Forces 13 101 9 [1,0,7,0,0,3,0,5,8,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step29955 : Forces 13 101 9 [1,0,7,0,0,3,0,5,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13788 : Forces 13 101 8 [1,0,7,0,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29950⟩, True.intro⟩, step29951⟩, step29952⟩, True.intro⟩, step29953⟩, True.intro⟩, step29954⟩, step29955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29956 : Forces 13 101 9 [1,0,0,7,0,3,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step117523 : Forces 13 101 11 [1,8,0,7,0,3,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187406 : Forces 13 101 12 [1,8,10,7,0,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step187407 : Forces 13 101 12 [1,8,10,7,11,3,0,5,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step187408 : Forces 13 101 12 [1,8,10,7,0,3,11,5,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step275513 : Forces 13 101 13 [1,8,10,7,0,3,0,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275514 : Forces 13 101 13 [1,8,10,7,12,3,0,5,11,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step275515 : Forces 13 101 13 [1,8,10,7,0,3,12,5,11,0,2,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step275516 : Forces 13 101 13 [1,8,10,7,0,3,0,5,11,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187409 : Forces 13 101 12 [1,8,10,7,0,3,0,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275514⟩, True.intro⟩, step275515⟩, True.intro⟩, True.intro⟩, step275516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187410 : Forces 13 101 12 [1,8,10,7,0,3,0,5,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step117524 : Forces 13 101 11 [1,8,10,7,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187407⟩, True.intro⟩, step187408⟩, True.intro⟩, step187409⟩, step187410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117525 : Forces 13 101 11 [1,8,0,7,10,3,0,5,0,0,2,4] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step187411 : Forces 13 101 12 [1,8,0,7,0,3,10,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187412 : Forces 13 101 12 [1,8,11,7,0,3,10,5,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step187413 : Forces 13 101 12 [1,8,0,7,11,3,10,5,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step187414 : Forces 13 101 12 [1,8,0,7,0,3,10,5,11,0,2,4] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187415 : Forces 13 101 12 [1,8,0,7,0,3,10,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117526 : Forces 13 101 11 [1,8,0,7,0,3,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187412⟩, True.intro⟩, step187413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187414⟩, step187415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117527 : Forces 13 101 11 [1,8,0,7,0,3,0,5,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step187416 : Forces 13 101 12 [1,8,0,7,0,3,0,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187417 : Forces 13 101 12 [1,8,11,7,0,3,0,5,0,10,2,4] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step187418 : Forces 13 101 12 [1,8,0,7,11,3,0,5,0,10,2,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step187419 : Forces 13 101 12 [1,8,0,7,0,3,11,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step187420 : Forces 13 101 12 [1,8,0,7,0,3,0,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117528 : Forces 13 101 11 [1,8,0,7,0,3,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step187416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187417⟩, True.intro⟩, step187418⟩, True.intro⟩, step187419⟩, True.intro⟩, step187420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63663 : Forces 13 101 10 [1,8,0,7,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117524⟩, True.intro⟩, step117525⟩, True.intro⟩, step117526⟩, True.intro⟩, step117527⟩, step117528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29957 : Forces 13 101 9 [1,8,0,7,0,3,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63663
  decide +kernel

theorem step63664 : Forces 13 101 10 [1,0,8,7,0,3,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step63665 : Forces 13 101 10 [1,9,8,7,0,3,0,5,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x6592d282649cc3c62903146),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step63666 : Forces 13 101 10 [1,0,8,7,9,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63667 : Forces 13 101 10 [1,0,8,7,0,3,9,5,0,0,2,4] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e312626414820a31a3082),(454,p 0x32a92940d14a40e1882),(455,p 0xca64a5018a50e1882)] ?_
  decide +kernel

theorem step63668 : Forces 13 101 10 [1,0,8,7,0,3,0,5,9,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314818a3122082)] ?_
  decide +kernel

theorem step63669 : Forces 13 101 10 [1,0,8,7,0,3,0,5,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step29958 : Forces 13 101 9 [1,0,8,7,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63665⟩, True.intro⟩, True.intro⟩, step63666⟩, True.intro⟩, step63667⟩, True.intro⟩, step63668⟩, step63669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29959 : Forces 13 101 9 [1,0,0,7,8,3,0,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step29960 : Forces 13 101 9 [1,0,0,7,0,3,8,5,0,0,2,4] [] Required := by
  refine priced 9998 [(397,p 0x32c98940c49c624c4c829079a3082),(133,p 0x32c96940949c4a4c3c62904922082),(993,p 0xca64a5034529048e1882),(66,p 0x94a438a1082)] ?_
  decide +kernel

theorem step29961 : Forces 13 101 9 [1,0,0,7,0,3,0,5,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63670 : Forces 13 101 10 [1,0,0,7,0,3,0,5,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63671 : Forces 13 101 10 [1,9,0,7,0,3,0,5,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63672 : Forces 13 101 10 [1,0,9,7,0,3,0,5,0,8,2,4] [] Required := by
  refine priced 10000 [(488,p 0xc98941324e622394818a3122082),(244,p 0xc96941120e61e314818a3122082),(609,p 0x5c94a0890730d18a4122082),(488,p 0x4c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step63673 : Forces 13 101 10 [1,0,0,7,9,3,0,5,0,8,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98941324e61272883906962882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63674 : Forces 13 101 10 [1,0,0,7,0,3,9,5,0,8,2,4] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step63675 : Forces 13 101 10 [1,0,0,7,0,3,0,5,9,8,2,4] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step29962 : Forces 13 101 9 [1,0,0,7,0,3,0,5,0,8,2,4] [] Required := by
  refine splitGap ?_ step63670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63671⟩, step63672⟩, True.intro⟩, step63673⟩, True.intro⟩, step63674⟩, True.intro⟩, step63675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13789 : Forces 13 101 8 [1,0,0,7,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29957⟩, step29958⟩, True.intro⟩, step29959⟩, True.intro⟩, step29960⟩, True.intro⟩, step29961⟩, step29962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29963 : Forces 13 101 9 [1,0,0,0,7,3,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step187421 : Forces 13 101 12 [1,8,0,0,7,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275517 : Forces 13 101 13 [1,8,11,0,7,3,0,5,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275518 : Forces 13 101 13 [1,8,11,12,7,3,0,5,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step275519 : Forces 13 101 13 [1,8,11,0,7,3,12,5,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step361244 : Forces 13 101 14 [1,8,11,0,7,3,0,5,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361245 : Forces 13 101 14 [1,8,11,13,7,3,0,5,12,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step361246 : Forces 13 101 14 [1,8,11,0,7,3,13,5,12,0,2,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38a51888e41862083102),(1429,p 0xc5282908)] ?_
  decide +kernel

theorem step361247 : Forces 13 101 14 [1,8,11,0,7,3,0,5,12,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275520 : Forces 13 101 13 [1,8,11,0,7,3,0,5,12,0,2,4] [] Required := by
  refine splitGap ?_ step361244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361245⟩, True.intro⟩, True.intro⟩, step361246⟩, True.intro⟩, True.intro⟩, step361247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361248 : Forces 13 101 14 [1,8,11,0,7,3,0,5,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361249 : Forces 13 101 14 [1,8,11,13,7,3,0,5,0,12,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step361250 : Forces 13 101 14 [1,8,11,0,7,3,13,5,0,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step361251 : Forces 13 101 14 [1,8,11,0,7,3,0,5,13,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step275521 : Forces 13 101 13 [1,8,11,0,7,3,0,5,0,12,2,4] [] Required := by
  refine splitGap ?_ step361248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361249⟩, True.intro⟩, True.intro⟩, step361250⟩, True.intro⟩, step361251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187422 : Forces 13 101 12 [1,8,11,0,7,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step275517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275518⟩, True.intro⟩, True.intro⟩, step275519⟩, True.intro⟩, step275520⟩, step275521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187423 : Forces 13 101 12 [1,8,0,11,7,3,0,5,0,0,2,4] [] Required := by
  refine priced 9995 [(312,p 0x1964c4a0992730939441c834618830c2),(313,p 0x1964c4a0992730939441c834518828c2),(312,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step187424 : Forces 13 101 12 [1,8,0,0,7,3,11,5,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187425 : Forces 13 101 12 [1,8,0,0,7,3,0,5,11,0,2,4] [] Required := by
  refine priced 9999 [(333,p 0x19314918a41728e612729134618830c2),(667,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step275522 : Forces 13 101 13 [1,8,0,0,7,3,0,5,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step410037 : Forces 13 101 15 [1,8,12,0,7,3,0,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step410038 : Forces 13 101 15 [1,8,12,14,7,3,0,5,0,11,2,4] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step410039 : Forces 13 101 15 [1,8,12,0,7,3,14,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step434815 : Forces 13 101 16 [1,8,12,0,7,3,0,5,14,11,2,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step434816 : Forces 13 101 16 [1,8,12,15,7,3,0,5,14,11,2,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step434817 : Forces 13 101 16 [1,8,12,0,7,3,15,5,14,11,2,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step410040 : Forces 13 101 15 [1,8,12,0,7,3,0,5,14,11,2,4] [] Required := by
  refine splitGap ?_ step434815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434816⟩, True.intro⟩, True.intro⟩, step434817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361252 : Forces 13 101 14 [1,8,12,0,7,3,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step410037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410038⟩, True.intro⟩, True.intro⟩, step410039⟩, True.intro⟩, step410040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275523 : Forces 13 101 13 [1,8,12,0,7,3,0,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361252
  decide +kernel

theorem step410041 : Forces 13 101 15 [1,8,0,12,7,3,0,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410042 : Forces 13 101 15 [1,8,14,12,7,3,0,5,0,11,2,4] [] Required := by
  refine collision 1 3 3 6 22 ?_
  decide +kernel

theorem step410043 : Forces 13 101 15 [1,8,0,12,7,3,14,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410044 : Forces 13 101 15 [1,8,0,12,7,3,0,5,14,11,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step361253 : Forces 13 101 14 [1,8,0,12,7,3,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step410041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410043⟩, True.intro⟩, step410044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275524 : Forces 13 101 13 [1,8,0,12,7,3,0,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361253
  decide +kernel

theorem step275525 : Forces 13 101 13 [1,8,0,0,7,3,12,5,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step275526 : Forces 13 101 13 [1,8,0,0,7,3,0,5,12,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step187426 : Forces 13 101 12 [1,8,0,0,7,3,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step275522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275523⟩, step275524⟩, True.intro⟩, True.intro⟩, step275525⟩, True.intro⟩, step275526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117529 : Forces 13 101 11 [1,8,0,0,7,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187422⟩, step187423⟩, True.intro⟩, True.intro⟩, step187424⟩, True.intro⟩, step187425⟩, step187426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63676 : Forces 13 101 10 [1,8,0,0,7,3,0,5,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step117529
  decide +kernel

theorem step29964 : Forces 13 101 9 [1,8,0,0,7,3,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63676
  decide +kernel

theorem step63677 : Forces 13 101 10 [1,0,8,0,7,3,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63678 : Forces 13 101 10 [1,9,8,0,7,3,0,5,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63679 : Forces 13 101 10 [1,0,8,9,7,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63680 : Forces 13 101 10 [1,0,8,0,7,3,9,5,0,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x1964c4a04a4e252612928f1c831a3082),(1,p 0x659252812938d18830e1882),(5,p 0x32b92940d10830e1882),(3,p 0x25290a1082)] ?_
  decide +kernel

theorem step63681 : Forces 13 101 10 [1,0,8,0,7,3,0,5,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63682 : Forces 13 101 10 [1,0,8,0,7,3,0,5,0,9,2,4] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e610728d1883122082),(1111,p 0x1e39cc10840a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step29965 : Forces 13 101 9 [1,0,8,0,7,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63678⟩, True.intro⟩, step63679⟩, True.intro⟩, True.intro⟩, step63680⟩, True.intro⟩, step63681⟩, step63682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29966 : Forces 13 101 9 [1,0,0,8,7,3,0,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step29967 : Forces 13 101 9 [1,0,0,0,7,3,8,5,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step29968 : Forces 13 101 9 [1,0,0,0,7,3,0,5,8,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step29969 : Forces 13 101 9 [1,0,0,0,7,3,0,5,0,8,2,4] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step13790 : Forces 13 101 8 [1,0,0,0,7,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29964⟩, step29965⟩, step29966⟩, True.intro⟩, True.intro⟩, step29967⟩, True.intro⟩, step29968⟩, step29969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13791 : Forces 13 101 8 [1,0,0,0,0,3,7,5,0,0,2,4] [] Required := by
  refine priced 10002 [(34,p 0x659312818938c498ba679a3082),(444,p 0x659312818938c4989a679a3082),(34,p 0x659312818938c4989a24922082),(751,p 0x6494a469248e1882),(580,p 0x1238a1082)] ?_
  decide +kernel

theorem step13792 : Forces 13 101 8 [1,0,0,0,0,3,0,5,7,0,2,4] [] Required := by
  refine priced 10001 [(278,p 0x64c52462904c93989a269a3082),(833,p 0x64c52462904c939889a5922082),(278,p 0x1ce71238a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step29970 : Forces 13 101 9 [1,0,0,0,0,3,0,5,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step29971 : Forces 13 101 9 [1,8,0,0,0,3,0,5,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29972 : Forces 13 101 9 [1,0,8,0,0,3,0,5,0,7,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step117530 : Forces 13 101 11 [1,0,0,8,0,3,0,5,0,7,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step275527 : Forces 13 101 13 [1,10,0,8,0,3,0,5,0,7,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step410045 : Forces 13 101 15 [1,10,12,8,0,3,0,5,0,7,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step410046 : Forces 13 101 15 [1,10,12,8,14,3,0,5,0,7,2,4] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step410047 : Forces 13 101 15 [1,10,12,8,0,3,14,5,0,7,2,4] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step410048 : Forces 13 101 15 [1,10,12,8,0,3,0,5,14,7,2,4] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step361254 : Forces 13 101 14 [1,10,12,8,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step410045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410046⟩, True.intro⟩, step410047⟩, True.intro⟩, step410048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275528 : Forces 13 101 13 [1,10,12,8,0,3,0,5,0,7,2,4] [] Required := by
  refine advance 9 12 ?_ step361254
  decide +kernel

theorem step275529 : Forces 13 101 13 [1,10,0,8,12,3,0,5,0,7,2,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c4a0990730839439c834418820c2),(556,p 0x3c739818c6)] ?_
  decide +kernel

theorem step275530 : Forces 13 101 13 [1,10,0,8,0,3,12,5,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394834418820c2),(1,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step275531 : Forces 13 101 13 [1,10,0,8,0,3,0,5,12,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187427 : Forces 13 101 12 [1,10,0,8,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step275527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275528⟩, True.intro⟩, step275529⟩, True.intro⟩, step275530⟩, True.intro⟩, step275531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117531 : Forces 13 101 11 [1,10,0,8,0,3,0,5,0,7,2,4] [] Required := by
  refine advance 0 2 ?_ step187427
  decide +kernel

theorem step187428 : Forces 13 101 12 [1,0,10,8,0,3,0,5,0,7,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step410049 : Forces 13 101 15 [1,11,10,8,0,3,0,5,0,7,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step410050 : Forces 13 101 15 [1,11,10,8,14,3,0,5,0,7,2,4] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step410051 : Forces 13 101 15 [1,11,10,8,0,3,14,5,0,7,2,4] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step410052 : Forces 13 101 15 [1,11,10,8,0,3,0,5,14,7,2,4] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step361255 : Forces 13 101 14 [1,11,10,8,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step410049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410050⟩, True.intro⟩, step410051⟩, True.intro⟩, step410052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275532 : Forces 13 101 13 [1,11,10,8,0,3,0,5,0,7,2,4] [] Required := by
  refine advance 9 12 ?_ step361255
  decide +kernel

theorem step187429 : Forces 13 101 12 [1,11,10,8,0,3,0,5,0,7,2,4] [] Required := by
  refine advance 0 2 ?_ step275532
  decide +kernel

theorem step187430 : Forces 13 101 12 [1,0,10,8,11,3,0,5,0,7,2,4] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step187431 : Forces 13 101 12 [1,0,10,8,0,3,11,5,0,7,2,4] [] Required := by
  refine priced 3335 [(139,p 0x64c4a0624e312626414820a31a3082),(972,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step187432 : Forces 13 101 12 [1,0,10,8,0,3,0,5,11,7,2,4] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step117532 : Forces 13 101 11 [1,0,10,8,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step187428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step187429⟩, True.intro⟩, True.intro⟩, step187430⟩, True.intro⟩, step187431⟩, True.intro⟩, step187432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117533 : Forces 13 101 11 [1,0,0,8,10,3,0,5,0,7,2,4] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step117534 : Forces 13 101 11 [1,0,0,8,0,3,10,5,0,7,2,4] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step117535 : Forces 13 101 11 [1,0,0,8,0,3,0,5,10,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step63683 : Forces 13 101 10 [1,0,0,8,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step117530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117531⟩, step117532⟩, True.intro⟩, step117533⟩, True.intro⟩, step117534⟩, True.intro⟩, step117535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29973 : Forces 13 101 9 [1,0,0,8,0,3,0,5,0,7,2,4] [] Required := by
  refine advance 9 11 ?_ step63683
  decide +kernel

theorem step29974 : Forces 13 101 9 [1,0,0,0,8,3,0,5,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x1931282649cc20e5226922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step29975 : Forces 13 101 9 [1,0,0,0,0,3,8,5,0,7,2,4] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step29976 : Forces 13 101 9 [1,0,0,0,0,3,0,5,8,7,2,4] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step13793 : Forces 13 101 8 [1,0,0,0,0,3,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step29970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29971⟩, step29972⟩, step29973⟩, step29974⟩, True.intro⟩, step29975⟩, True.intro⟩, step29976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13794 : Forces 13 101 8 [1,0,0,0,0,3,0,0,5,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

end Pure13L101
