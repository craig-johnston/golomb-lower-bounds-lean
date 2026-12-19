import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37543 : Forces 13 101 9 [1,0,0,5,0,3,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139304 : Forces 13 101 11 [1,8,0,5,0,3,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216338 : Forces 13 101 12 [1,8,10,5,0,3,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216339 : Forces 13 101 12 [1,8,10,5,11,3,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step216340 : Forces 13 101 12 [1,8,10,5,0,3,11,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step216341 : Forces 13 101 12 [1,8,10,5,0,3,0,7,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step216342 : Forces 13 101 12 [1,8,10,5,0,3,0,7,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step139305 : Forces 13 101 11 [1,8,10,5,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step216338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216339⟩, True.intro⟩, step216340⟩, True.intro⟩, step216341⟩, step216342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216343 : Forces 13 101 12 [1,8,0,5,10,3,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step216344 : Forces 13 101 12 [1,8,11,5,10,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step216345 : Forces 13 101 12 [1,8,0,5,10,3,11,7,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 18 ?_
  decide +kernel

theorem step216346 : Forces 13 101 12 [1,8,0,5,10,3,0,7,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step216347 : Forces 13 101 12 [1,8,0,5,10,3,0,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step139306 : Forces 13 101 11 [1,8,0,5,10,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step216343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216345⟩, True.intro⟩, step216346⟩, step216347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216348 : Forces 13 101 12 [1,8,0,5,0,3,10,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216349 : Forces 13 101 12 [1,8,11,5,0,3,10,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step216350 : Forces 13 101 12 [1,8,0,5,11,3,10,7,0,0,4,2] [] Required := by
  refine priced 9998 [(339,p 0xcb2625031271893094944a4844718838c2),(169,p 0x32c96940949c4a4c3c618830c2),(1187,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step309117 : Forces 13 101 13 [1,8,0,5,0,3,10,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309118 : Forces 13 101 13 [1,8,12,5,0,3,10,7,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step309119 : Forces 13 101 13 [1,8,0,5,12,3,10,7,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step309120 : Forces 13 101 13 [1,8,0,5,0,3,10,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216351 : Forces 13 101 12 [1,8,0,5,0,3,10,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step309117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309118⟩, True.intro⟩, step309119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216352 : Forces 13 101 12 [1,8,0,5,0,3,10,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step139307 : Forces 13 101 11 [1,8,0,5,0,3,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step216348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216349⟩, True.intro⟩, step216350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216351⟩, step216352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216353 : Forces 13 101 12 [1,8,0,5,0,3,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309121 : Forces 13 101 13 [1,8,11,5,0,3,0,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309122 : Forces 13 101 13 [1,8,11,5,12,3,0,7,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step309123 : Forces 13 101 13 [1,8,11,5,0,3,12,7,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step309124 : Forces 13 101 13 [1,8,11,5,0,3,0,7,10,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216354 : Forces 13 101 12 [1,8,11,5,0,3,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step309121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309122⟩, True.intro⟩, step309123⟩, True.intro⟩, True.intro⟩, step309124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309125 : Forces 13 101 13 [1,8,0,5,11,3,0,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309126 : Forces 13 101 13 [1,8,12,5,11,3,0,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309127 : Forces 13 101 13 [1,8,0,5,11,3,12,7,10,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step309128 : Forces 13 101 13 [1,8,0,5,11,3,0,7,10,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step216355 : Forces 13 101 12 [1,8,0,5,11,3,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step309125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309127⟩, True.intro⟩, True.intro⟩, step309128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309129 : Forces 13 101 13 [1,8,0,5,0,3,11,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309130 : Forces 13 101 13 [1,8,12,5,0,3,11,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309131 : Forces 13 101 13 [1,8,0,5,12,3,11,7,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step309132 : Forces 13 101 13 [1,8,0,5,0,3,11,7,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step216356 : Forces 13 101 12 [1,8,0,5,0,3,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step309129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309130⟩, True.intro⟩, step309131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216357 : Forces 13 101 12 [1,8,0,5,0,3,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139308 : Forces 13 101 11 [1,8,0,5,0,3,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step216353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216354⟩, True.intro⟩, step216355⟩, True.intro⟩, step216356⟩, True.intro⟩, True.intro⟩, step216357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216358 : Forces 13 101 12 [1,8,0,5,0,3,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216359 : Forces 13 101 12 [1,8,11,5,0,3,0,7,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216360 : Forces 13 101 12 [1,8,0,5,11,3,0,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216361 : Forces 13 101 12 [1,8,0,5,0,3,11,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step309133 : Forces 13 101 13 [1,8,0,5,0,3,0,7,11,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309134 : Forces 13 101 13 [1,8,12,5,0,3,0,7,11,10,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step381050 : Forces 13 101 14 [1,8,0,5,12,3,0,7,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step381051 : Forces 13 101 14 [1,8,13,5,12,3,0,7,11,10,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step381052 : Forces 13 101 14 [1,8,0,5,12,3,13,7,11,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step309135 : Forces 13 101 13 [1,8,0,5,12,3,0,7,11,10,4,2] [] Required := by
  refine splitGap ?_ step381050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309136 : Forces 13 101 13 [1,8,0,5,0,3,12,7,11,10,4,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step216362 : Forces 13 101 12 [1,8,0,5,0,3,0,7,11,10,4,2] [] Required := by
  refine splitGap ?_ step309133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309134⟩, True.intro⟩, step309135⟩, True.intro⟩, step309136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139309 : Forces 13 101 11 [1,8,0,5,0,3,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step216358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216359⟩, True.intro⟩, step216360⟩, True.intro⟩, step216361⟩, True.intro⟩, step216362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78997 : Forces 13 101 10 [1,8,0,5,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139305⟩, True.intro⟩, step139306⟩, True.intro⟩, step139307⟩, True.intro⟩, step139308⟩, step139309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37544 : Forces 13 101 9 [1,8,0,5,0,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step78997
  decide +kernel

theorem step78998 : Forces 13 101 10 [1,0,8,5,0,3,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step78999 : Forces 13 101 10 [1,9,8,5,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step79000 : Forces 13 101 10 [1,0,8,5,9,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step139310 : Forces 13 101 11 [1,0,8,5,0,3,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139311 : Forces 13 101 11 [1,10,8,5,0,3,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step139312 : Forces 13 101 11 [1,0,8,5,10,3,9,7,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step139313 : Forces 13 101 11 [1,0,8,5,0,3,9,7,10,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step139314 : Forces 13 101 11 [1,0,8,5,0,3,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step79001 : Forces 13 101 10 [1,0,8,5,0,3,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139311⟩, True.intro⟩, True.intro⟩, step139312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139313⟩, step139314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79002 : Forces 13 101 10 [1,0,8,5,0,3,0,7,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step79003 : Forces 13 101 10 [1,0,8,5,0,3,0,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step37545 : Forces 13 101 9 [1,0,8,5,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step78998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78999⟩, True.intro⟩, True.intro⟩, step79000⟩, True.intro⟩, step79001⟩, True.intro⟩, step79002⟩, step79003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37546 : Forces 13 101 9 [1,0,0,5,8,3,0,7,0,0,4,2] [] Required := by
  refine priced 9999 [(595,p 0x32c98941324e610728839069a3082),(357,p 0x32c98941324e61072883906922082),(238,p 0xc92948f1ce60a1082),(239,p 0x1925290a1082)] ?_
  decide +kernel

theorem step79004 : Forces 13 101 10 [1,0,0,5,0,3,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step309137 : Forces 13 101 13 [1,9,0,5,0,3,8,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step381053 : Forces 13 101 14 [1,9,12,5,0,3,8,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step381054 : Forces 13 101 14 [1,9,12,5,13,3,8,7,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step420504 : Forces 13 101 15 [1,9,12,5,0,3,8,7,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step420505 : Forces 13 101 15 [1,9,12,5,14,3,8,7,13,0,4,2] [] Required := by
  refine collision 2 5 5 9 31 ?_
  decide +kernel

theorem step420506 : Forces 13 101 15 [1,9,12,5,0,3,8,7,13,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step381055 : Forces 13 101 14 [1,9,12,5,0,3,8,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step420504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381056 : Forces 13 101 14 [1,9,12,5,0,3,8,7,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step309138 : Forces 13 101 13 [1,9,12,5,0,3,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step381053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381055⟩, step381056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309139 : Forces 13 101 13 [1,9,0,5,12,3,8,7,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step381057 : Forces 13 101 14 [1,9,0,5,0,3,8,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381058 : Forces 13 101 14 [1,9,13,5,0,3,8,7,12,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step381059 : Forces 13 101 14 [1,9,0,5,13,3,8,7,12,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step381060 : Forces 13 101 14 [1,9,0,5,0,3,8,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step309140 : Forces 13 101 13 [1,9,0,5,0,3,8,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step381057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381058⟩, True.intro⟩, step381059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309141 : Forces 13 101 13 [1,9,0,5,0,3,8,7,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step216363 : Forces 13 101 12 [1,9,0,5,0,3,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step309137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309138⟩, True.intro⟩, step309139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309140⟩, step309141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139315 : Forces 13 101 11 [1,9,0,5,0,3,8,7,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step216363
  decide +kernel

theorem step79005 : Forces 13 101 10 [1,9,0,5,0,3,8,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139315
  decide +kernel

theorem step139316 : Forces 13 101 11 [1,0,9,5,0,3,8,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139317 : Forces 13 101 11 [1,10,9,5,0,3,8,7,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step139318 : Forces 13 101 11 [1,0,9,5,10,3,8,7,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step139319 : Forces 13 101 11 [1,0,9,5,0,3,8,7,10,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step139320 : Forces 13 101 11 [1,0,9,5,0,3,8,7,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step79006 : Forces 13 101 10 [1,0,9,5,0,3,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139317⟩, True.intro⟩, True.intro⟩, step139318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139319⟩, step139320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79007 : Forces 13 101 10 [1,0,0,5,9,3,8,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step79008 : Forces 13 101 10 [1,0,0,5,0,3,8,7,9,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step79009 : Forces 13 101 10 [1,0,0,5,0,3,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step37547 : Forces 13 101 9 [1,0,0,5,0,3,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step79004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79005⟩, step79006⟩, True.intro⟩, step79007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79008⟩, step79009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79010 : Forces 13 101 10 [1,0,0,5,0,3,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step216364 : Forces 13 101 12 [1,9,0,5,0,3,0,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309142 : Forces 13 101 13 [1,9,11,5,0,3,0,7,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309143 : Forces 13 101 13 [1,9,11,5,12,3,0,7,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309144 : Forces 13 101 13 [1,9,11,5,0,3,12,7,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309145 : Forces 13 101 13 [1,9,11,5,0,3,0,7,8,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216365 : Forces 13 101 12 [1,9,11,5,0,3,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step309142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309143⟩, True.intro⟩, step309144⟩, True.intro⟩, True.intro⟩, step309145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216366 : Forces 13 101 12 [1,9,0,5,11,3,0,7,8,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939441c834618830c2),(833,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step309146 : Forces 13 101 13 [1,9,0,5,0,3,11,7,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309147 : Forces 13 101 13 [1,9,12,5,0,3,11,7,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step309148 : Forces 13 101 13 [1,9,0,5,12,3,11,7,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309149 : Forces 13 101 13 [1,9,0,5,0,3,11,7,8,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step216367 : Forces 13 101 12 [1,9,0,5,0,3,11,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step309146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309147⟩, True.intro⟩, step309148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216368 : Forces 13 101 12 [1,9,0,5,0,3,0,7,8,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139321 : Forces 13 101 11 [1,9,0,5,0,3,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step216364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216365⟩, True.intro⟩, step216366⟩, True.intro⟩, step216367⟩, True.intro⟩, True.intro⟩, step216368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79011 : Forces 13 101 10 [1,9,0,5,0,3,0,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139321
  decide +kernel

theorem step79012 : Forces 13 101 10 [1,0,9,5,0,3,0,7,8,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step79013 : Forces 13 101 10 [1,0,0,5,9,3,0,7,8,0,4,2] [] Required := by
  refine priced 5001 [(185,p 0x19314918a41524e612728839069a3082),(93,p 0x19314918a41524e61272883906962882),(185,p 0x19314918a41320e61072883906962882)] ?_
  decide +kernel

theorem step79014 : Forces 13 101 10 [1,0,0,5,0,3,9,7,8,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step79015 : Forces 13 101 10 [1,0,0,5,0,3,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step37548 : Forces 13 101 9 [1,0,0,5,0,3,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step79010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79011⟩, step79012⟩, True.intro⟩, step79013⟩, True.intro⟩, step79014⟩, True.intro⟩, True.intro⟩, step79015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79016 : Forces 13 101 10 [1,0,0,5,0,3,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step216369 : Forces 13 101 12 [1,9,0,5,0,3,0,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216370 : Forces 13 101 12 [1,9,11,5,0,3,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216371 : Forces 13 101 12 [1,9,0,5,11,3,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216372 : Forces 13 101 12 [1,9,0,5,0,3,11,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216373 : Forces 13 101 12 [1,9,0,5,0,3,0,7,11,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step139322 : Forces 13 101 11 [1,9,0,5,0,3,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step216369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216370⟩, True.intro⟩, step216371⟩, True.intro⟩, step216372⟩, True.intro⟩, step216373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79017 : Forces 13 101 10 [1,9,0,5,0,3,0,7,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step139322
  decide +kernel

theorem step79018 : Forces 13 101 10 [1,0,9,5,0,3,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step79019 : Forces 13 101 10 [1,0,0,5,9,3,0,7,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step79020 : Forces 13 101 10 [1,0,0,5,0,3,9,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step79021 : Forces 13 101 10 [1,0,0,5,0,3,0,7,9,8,4,2] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4c829079a3082),(128,p 0x2e59cc44829069a3082),(45,p 0x2a51cc44729069a3082),(21,p 0x2241cc4472906922082),(12,p 0x2241cc4462904922082),(907,p 0x2241cc3c62904922082),(21,p 0x2241cc3c629048e1882),(317,p 0x2241cc3c629038e1882),(66,p 0x890730629438e1882),(140,p 0x78e730629438e1882)] ?_
  decide +kernel

theorem step37549 : Forces 13 101 9 [1,0,0,5,0,3,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step79016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79017⟩, step79018⟩, True.intro⟩, step79019⟩, True.intro⟩, step79020⟩, True.intro⟩, step79021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16863 : Forces 13 101 8 [1,0,0,5,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step37543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37544⟩, step37545⟩, True.intro⟩, step37546⟩, True.intro⟩, step37547⟩, True.intro⟩, step37548⟩, step37549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37550 : Forces 13 101 9 [1,0,0,5,0,3,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step139323 : Forces 13 101 11 [1,8,0,5,0,3,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216374 : Forces 13 101 12 [1,8,10,5,0,3,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216375 : Forces 13 101 12 [1,8,10,5,11,3,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step309150 : Forces 13 101 13 [1,8,10,5,0,3,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309151 : Forces 13 101 13 [1,8,10,5,12,3,11,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step309152 : Forces 13 101 13 [1,8,10,5,0,3,11,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step309153 : Forces 13 101 13 [1,8,10,5,0,3,11,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216376 : Forces 13 101 12 [1,8,10,5,0,3,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309151⟩, True.intro⟩, True.intro⟩, step309152⟩, True.intro⟩, step309153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216377 : Forces 13 101 12 [1,8,10,5,0,3,0,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step216378 : Forces 13 101 12 [1,8,10,5,0,3,0,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step139324 : Forces 13 101 11 [1,8,10,5,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216375⟩, True.intro⟩, step216376⟩, step216377⟩, True.intro⟩, step216378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216379 : Forces 13 101 12 [1,8,0,5,10,3,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216380 : Forces 13 101 12 [1,8,11,5,10,3,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step309154 : Forces 13 101 13 [1,8,0,5,10,3,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309155 : Forces 13 101 13 [1,8,12,5,10,3,11,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step309156 : Forces 13 101 13 [1,8,0,5,10,3,11,12,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309157 : Forces 13 101 13 [1,8,0,5,10,3,11,0,7,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216381 : Forces 13 101 12 [1,8,0,5,10,3,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309156⟩, True.intro⟩, step309157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216382 : Forces 13 101 12 [1,8,0,5,10,3,0,11,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step216383 : Forces 13 101 12 [1,8,0,5,10,3,0,0,7,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step139325 : Forces 13 101 11 [1,8,0,5,10,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216381⟩, step216382⟩, True.intro⟩, step216383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216384 : Forces 13 101 12 [1,8,0,5,0,3,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step309158 : Forces 13 101 13 [1,8,11,5,0,3,10,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309159 : Forces 13 101 13 [1,8,11,5,12,3,10,0,7,0,4,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step309160 : Forces 13 101 13 [1,8,11,5,0,3,10,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step309161 : Forces 13 101 13 [1,8,11,5,0,3,10,0,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216385 : Forces 13 101 12 [1,8,11,5,0,3,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309159⟩, True.intro⟩, True.intro⟩, step309160⟩, True.intro⟩, step309161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309162 : Forces 13 101 13 [1,8,0,5,11,3,10,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309163 : Forces 13 101 13 [1,8,12,5,11,3,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step309164 : Forces 13 101 13 [1,8,0,5,11,3,10,12,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step309165 : Forces 13 101 13 [1,8,0,5,11,3,10,0,7,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step216386 : Forces 13 101 12 [1,8,0,5,11,3,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309164⟩, True.intro⟩, step309165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309166 : Forces 13 101 13 [1,8,0,5,0,3,10,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309167 : Forces 13 101 13 [1,8,12,5,0,3,10,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step309168 : Forces 13 101 13 [1,8,0,5,12,3,10,11,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309169 : Forces 13 101 13 [1,8,0,5,0,3,10,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216387 : Forces 13 101 12 [1,8,0,5,0,3,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step309166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309167⟩, True.intro⟩, step309168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309170 : Forces 13 101 13 [1,8,0,5,0,3,10,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309171 : Forces 13 101 13 [1,8,12,5,0,3,10,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309172 : Forces 13 101 13 [1,8,0,5,12,3,10,0,7,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309173 : Forces 13 101 13 [1,8,0,5,0,3,10,12,7,11,4,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step216388 : Forces 13 101 12 [1,8,0,5,0,3,10,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step309170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309171⟩, True.intro⟩, step309172⟩, True.intro⟩, True.intro⟩, step309173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139326 : Forces 13 101 11 [1,8,0,5,0,3,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216385⟩, True.intro⟩, step216386⟩, True.intro⟩, True.intro⟩, step216387⟩, True.intro⟩, step216388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216389 : Forces 13 101 12 [1,8,0,5,0,3,0,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309174 : Forces 13 101 13 [1,8,11,5,0,3,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309175 : Forces 13 101 13 [1,8,11,5,12,3,0,10,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step309176 : Forces 13 101 13 [1,8,11,5,0,3,12,10,7,0,4,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step309177 : Forces 13 101 13 [1,8,11,5,0,3,0,10,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216390 : Forces 13 101 12 [1,8,11,5,0,3,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step309174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309175⟩, True.intro⟩, step309176⟩, True.intro⟩, True.intro⟩, step309177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309178 : Forces 13 101 13 [1,8,0,5,11,3,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309179 : Forces 13 101 13 [1,8,12,5,11,3,0,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309180 : Forces 13 101 13 [1,8,0,5,11,3,12,10,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309181 : Forces 13 101 13 [1,8,0,5,11,3,0,10,7,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step216391 : Forces 13 101 12 [1,8,0,5,11,3,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step309178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309180⟩, True.intro⟩, True.intro⟩, step309181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309182 : Forces 13 101 13 [1,8,0,5,0,3,11,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309183 : Forces 13 101 13 [1,8,12,5,0,3,11,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309184 : Forces 13 101 13 [1,8,0,5,12,3,11,10,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step309185 : Forces 13 101 13 [1,8,0,5,0,3,11,10,7,12,4,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step216392 : Forces 13 101 12 [1,8,0,5,0,3,11,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step309182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309183⟩, True.intro⟩, step309184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216393 : Forces 13 101 12 [1,8,0,5,0,3,0,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139327 : Forces 13 101 11 [1,8,0,5,0,3,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step216389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216390⟩, True.intro⟩, step216391⟩, True.intro⟩, step216392⟩, True.intro⟩, True.intro⟩, step216393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216394 : Forces 13 101 12 [1,8,0,5,0,3,0,0,7,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216395 : Forces 13 101 12 [1,8,11,5,0,3,0,0,7,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216396 : Forces 13 101 12 [1,8,0,5,11,3,0,0,7,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216397 : Forces 13 101 12 [1,8,0,5,0,3,11,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step216398 : Forces 13 101 12 [1,8,0,5,0,3,0,11,7,10,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step139328 : Forces 13 101 11 [1,8,0,5,0,3,0,0,7,10,4,2] [] Required := by
  refine splitGap ?_ step216394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216395⟩, True.intro⟩, step216396⟩, True.intro⟩, step216397⟩, step216398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79022 : Forces 13 101 10 [1,8,0,5,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139324⟩, True.intro⟩, step139325⟩, True.intro⟩, step139326⟩, step139327⟩, True.intro⟩, step139328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37551 : Forces 13 101 9 [1,8,0,5,0,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79022
  decide +kernel

theorem step37552 : Forces 13 101 9 [1,0,8,5,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step37553 : Forces 13 101 9 [1,0,0,5,8,3,0,0,7,0,4,2] [] Required := by
  refine priced 10004 [(213,p 0x32629265524e612728839069a3082),(532,p 0x32629265324e610728839069a3082),(319,p 0xc96a4933c739838a1082),(745,p 0x16a5113c739838a1082)] ?_
  decide +kernel

theorem step37554 : Forces 13 101 9 [1,0,0,5,0,3,8,0,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step79023 : Forces 13 101 10 [1,0,0,5,0,3,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step216399 : Forces 13 101 12 [1,9,0,5,0,3,0,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309186 : Forces 13 101 13 [1,9,11,5,0,3,0,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309187 : Forces 13 101 13 [1,9,11,5,12,3,0,8,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309188 : Forces 13 101 13 [1,9,11,5,0,3,12,8,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309189 : Forces 13 101 13 [1,9,11,5,0,3,0,8,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216400 : Forces 13 101 12 [1,9,11,5,0,3,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step309186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309187⟩, True.intro⟩, step309188⟩, True.intro⟩, True.intro⟩, step309189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216401 : Forces 13 101 12 [1,9,0,5,11,3,0,8,7,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939441c834618830c2),(833,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step309190 : Forces 13 101 13 [1,9,0,5,0,3,11,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309191 : Forces 13 101 13 [1,9,12,5,0,3,11,8,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step309192 : Forces 13 101 13 [1,9,0,5,12,3,11,8,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309193 : Forces 13 101 13 [1,9,0,5,0,3,11,8,7,12,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step216402 : Forces 13 101 12 [1,9,0,5,0,3,11,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step309190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309191⟩, True.intro⟩, step309192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216403 : Forces 13 101 12 [1,9,0,5,0,3,0,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139329 : Forces 13 101 11 [1,9,0,5,0,3,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step216399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216400⟩, True.intro⟩, step216401⟩, True.intro⟩, step216402⟩, True.intro⟩, True.intro⟩, step216403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79024 : Forces 13 101 10 [1,9,0,5,0,3,0,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139329
  decide +kernel

theorem step79025 : Forces 13 101 10 [1,0,9,5,0,3,0,8,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394818a3122082),(1,p 0x19314914a41324e61e394818a3122082)] ?_
  decide +kernel

theorem step79026 : Forces 13 101 10 [1,0,0,5,9,3,0,8,7,0,4,2] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728839069a3082),(536,p 0x19314918a41324e61072873906922082),(178,p 0xc98a48c52089073073946922082)] ?_
  decide +kernel

theorem step79027 : Forces 13 101 10 [1,0,0,5,0,3,9,8,7,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step79028 : Forces 13 101 10 [1,0,0,5,0,3,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step37555 : Forces 13 101 9 [1,0,0,5,0,3,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step79023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79024⟩, step79025⟩, True.intro⟩, step79026⟩, True.intro⟩, step79027⟩, True.intro⟩, True.intro⟩, step79028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37556 : Forces 13 101 9 [1,0,0,5,0,3,0,0,7,8,4,2] [] Required := by
  refine priced 10000 [(625,p 0xca649cc3c72904922082),(313,p 0x9a641cc3c62904922082),(312,p 0x9a241cc3c629048e1882),(781,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16864 : Forces 13 101 8 [1,0,0,5,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step37550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37551⟩, step37552⟩, True.intro⟩, step37553⟩, True.intro⟩, step37554⟩, step37555⟩, True.intro⟩, step37556⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
