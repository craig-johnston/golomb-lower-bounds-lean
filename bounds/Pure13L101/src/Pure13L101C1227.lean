import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37059 : Forces 13 101 9 [1,0,0,4,0,3,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step138466 : Forces 13 101 11 [1,8,0,4,0,3,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138467 : Forces 13 101 11 [1,8,10,4,0,3,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step138468 : Forces 13 101 11 [1,8,0,4,10,3,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step215571 : Forces 13 101 12 [1,8,0,4,0,3,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215572 : Forces 13 101 12 [1,8,11,4,0,3,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step215573 : Forces 13 101 12 [1,8,0,4,11,3,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x659312814938a4984a4a34618830c2),(333,p 0x195494a04a4e24418820c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step308382 : Forces 13 101 13 [1,8,0,4,0,3,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308383 : Forces 13 101 13 [1,8,12,4,0,3,10,6,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step308384 : Forces 13 101 13 [1,8,0,4,12,3,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step308385 : Forces 13 101 13 [1,8,0,4,0,3,10,6,11,12,5,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215574 : Forces 13 101 12 [1,8,0,4,0,3,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step308382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308383⟩, True.intro⟩, step308384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215575 : Forces 13 101 12 [1,8,0,4,0,3,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step138469 : Forces 13 101 11 [1,8,0,4,0,3,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step215571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215572⟩, True.intro⟩, step215573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215574⟩, step215575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215576 : Forces 13 101 12 [1,8,0,4,0,3,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308386 : Forces 13 101 13 [1,8,11,4,0,3,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308387 : Forces 13 101 13 [1,8,11,4,12,3,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step308388 : Forces 13 101 13 [1,8,11,4,0,3,12,6,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step308389 : Forces 13 101 13 [1,8,11,4,0,3,0,6,10,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step215577 : Forces 13 101 12 [1,8,11,4,0,3,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step308386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308387⟩, True.intro⟩, step308388⟩, True.intro⟩, True.intro⟩, step308389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215578 : Forces 13 101 12 [1,8,0,4,11,3,0,6,10,0,5,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step308390 : Forces 13 101 13 [1,8,0,4,0,3,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308391 : Forces 13 101 13 [1,8,12,4,0,3,11,6,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step308392 : Forces 13 101 13 [1,8,0,4,12,3,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step308393 : Forces 13 101 13 [1,8,0,4,0,3,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step215579 : Forces 13 101 12 [1,8,0,4,0,3,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step308390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308391⟩, True.intro⟩, step308392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215580 : Forces 13 101 12 [1,8,0,4,0,3,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step138470 : Forces 13 101 11 [1,8,0,4,0,3,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step215576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215577⟩, True.intro⟩, step215578⟩, True.intro⟩, step215579⟩, True.intro⟩, True.intro⟩, step215580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215581 : Forces 13 101 12 [1,8,0,4,0,3,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215582 : Forces 13 101 12 [1,8,11,4,0,3,0,6,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step215583 : Forces 13 101 12 [1,8,0,4,11,3,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step215584 : Forces 13 101 12 [1,8,0,4,0,3,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step215585 : Forces 13 101 12 [1,8,0,4,0,3,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step138471 : Forces 13 101 11 [1,8,0,4,0,3,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step215581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215582⟩, True.intro⟩, step215583⟩, True.intro⟩, step215584⟩, True.intro⟩, step215585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78153 : Forces 13 101 10 [1,8,0,4,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step138466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138467⟩, True.intro⟩, step138468⟩, True.intro⟩, step138469⟩, True.intro⟩, step138470⟩, step138471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37060 : Forces 13 101 9 [1,8,0,4,0,3,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78153
  decide +kernel

theorem step78154 : Forces 13 101 10 [1,0,8,4,0,3,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step78155 : Forces 13 101 10 [1,9,8,4,0,3,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step78156 : Forces 13 101 10 [1,0,8,4,9,3,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step78157 : Forces 13 101 10 [1,0,8,4,0,3,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step78158 : Forces 13 101 10 [1,0,8,4,0,3,0,6,9,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x19314918a41524e622414818a31a3082),(952,p 0x19314916a41324e61e314818a3122082),(715,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step78159 : Forces 13 101 10 [1,0,8,4,0,3,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(595,p 0xc98941324e622394818a3122082),(119,p 0xc98941324e61e314818a3122082),(953,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step37061 : Forces 13 101 9 [1,0,8,4,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step78154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78155⟩, True.intro⟩, True.intro⟩, step78156⟩, True.intro⟩, step78157⟩, True.intro⟩, step78158⟩, step78159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37062 : Forces 13 101 9 [1,0,0,4,8,3,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step78160 : Forces 13 101 10 [1,0,0,4,0,3,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step308394 : Forces 13 101 13 [1,9,0,4,0,3,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step380597 : Forces 13 101 14 [1,9,12,4,0,3,8,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step380598 : Forces 13 101 14 [1,9,12,4,13,3,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step380599 : Forces 13 101 14 [1,9,12,4,0,3,8,6,13,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step439355 : Forces 13 101 16 [1,9,12,4,0,3,8,6,0,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step439356 : Forces 13 101 16 [1,9,12,4,15,3,8,6,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step439357 : Forces 13 101 16 [1,9,12,4,0,3,8,6,15,13,5,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step420214 : Forces 13 101 15 [1,9,12,4,0,3,8,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step439355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380600 : Forces 13 101 14 [1,9,12,4,0,3,8,6,0,13,5,2] [] Required := by
  refine advance 6 8 ?_ step420214
  decide +kernel

theorem step308395 : Forces 13 101 13 [1,9,12,4,0,3,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step380597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380599⟩, step380600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308396 : Forces 13 101 13 [1,9,0,4,12,3,8,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32c94940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step308397 : Forces 13 101 13 [1,9,0,4,0,3,8,6,12,0,5,2] [] Required := by
  refine priced 51 [(2,p 0xc98a48c520628e314626494844618830c2),(3,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step308398 : Forces 13 101 13 [1,9,0,4,0,3,8,6,0,12,5,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step215586 : Forces 13 101 12 [1,9,0,4,0,3,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step308394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308395⟩, True.intro⟩, step308396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308397⟩, step308398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138472 : Forces 13 101 11 [1,9,0,4,0,3,8,6,0,0,5,2] [] Required := by
  refine advance 5 7 ?_ step215586
  decide +kernel

theorem step78161 : Forces 13 101 10 [1,9,0,4,0,3,8,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138472
  decide +kernel

theorem step78162 : Forces 13 101 10 [1,0,9,4,0,3,8,6,0,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e312626414820a31a3082),(384,p 0x655252812938d18a4122082),(193,p 0x32a92940d18a4122082),(384,p 0x32a92940d14a4122082),(192,p 0x1725290a1082)] ?_
  decide +kernel

theorem step78163 : Forces 13 101 10 [1,0,0,4,9,3,8,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step78164 : Forces 13 101 10 [1,0,0,4,0,3,8,6,9,0,5,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step78165 : Forces 13 101 10 [1,0,0,4,0,3,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step37063 : Forces 13 101 9 [1,0,0,4,0,3,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step78160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78161⟩, step78162⟩, True.intro⟩, step78163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78164⟩, step78165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78166 : Forces 13 101 10 [1,0,0,4,0,3,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step215587 : Forces 13 101 12 [1,9,0,4,0,3,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308399 : Forces 13 101 13 [1,9,11,4,0,3,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308400 : Forces 13 101 13 [1,9,11,4,12,3,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step308401 : Forces 13 101 13 [1,9,11,4,0,3,12,6,8,0,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step308402 : Forces 13 101 13 [1,9,11,4,0,3,0,6,8,12,5,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step215588 : Forces 13 101 12 [1,9,11,4,0,3,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step308399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308400⟩, True.intro⟩, step308401⟩, True.intro⟩, True.intro⟩, step308402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215589 : Forces 13 101 12 [1,9,0,4,11,3,0,6,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step215590 : Forces 13 101 12 [1,9,0,4,0,3,11,6,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step215591 : Forces 13 101 12 [1,9,0,4,0,3,0,6,8,11,5,2] [] Required := by
  refine priced 10003 [(385,p 0x1528e622414834618830c2),(384,p 0x1324e61e314834418820c2),(385,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step138473 : Forces 13 101 11 [1,9,0,4,0,3,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step215587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215588⟩, True.intro⟩, step215589⟩, True.intro⟩, step215590⟩, True.intro⟩, True.intro⟩, step215591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78167 : Forces 13 101 10 [1,9,0,4,0,3,0,6,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138473
  decide +kernel

theorem step78168 : Forces 13 101 10 [1,0,9,4,0,3,0,6,8,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x19314918a41524e622414818a31a3082),(952,p 0x19314916a41324e61e314818a3122082),(715,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step78169 : Forces 13 101 10 [1,0,0,4,9,3,0,6,8,0,5,2] [] Required := by
  refine priced 5001 [(185,p 0x19314918a41524e612728839069a3082),(93,p 0x19314918a41524e61272883906962882),(185,p 0x19314918a41320e61072883906962882)] ?_
  decide +kernel

theorem step78170 : Forces 13 101 10 [1,0,0,4,0,3,9,6,8,0,5,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step78171 : Forces 13 101 10 [1,0,0,4,0,3,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step37064 : Forces 13 101 9 [1,0,0,4,0,3,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step78166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78167⟩, step78168⟩, True.intro⟩, step78169⟩, True.intro⟩, step78170⟩, True.intro⟩, True.intro⟩, step78171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78172 : Forces 13 101 10 [1,0,0,4,0,3,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step215592 : Forces 13 101 12 [1,9,0,4,0,3,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215593 : Forces 13 101 12 [1,9,11,4,0,3,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step215594 : Forces 13 101 12 [1,9,0,4,11,3,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step308403 : Forces 13 101 13 [1,9,0,4,0,3,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308404 : Forces 13 101 13 [1,9,12,4,0,3,11,6,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step308405 : Forces 13 101 13 [1,9,0,4,12,3,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308406 : Forces 13 101 13 [1,9,0,4,0,3,11,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step215595 : Forces 13 101 12 [1,9,0,4,0,3,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step308403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308404⟩, True.intro⟩, step308405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215596 : Forces 13 101 12 [1,9,0,4,0,3,0,6,11,8,5,2] [] Required := by
  refine priced 10003 [(385,p 0x1528e622414834618830c2),(384,p 0x1324e61e314834418820c2),(385,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step138474 : Forces 13 101 11 [1,9,0,4,0,3,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step215592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215593⟩, True.intro⟩, step215594⟩, True.intro⟩, step215595⟩, True.intro⟩, step215596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78173 : Forces 13 101 10 [1,9,0,4,0,3,0,6,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step138474
  decide +kernel

theorem step78174 : Forces 13 101 10 [1,0,9,4,0,3,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step78175 : Forces 13 101 10 [1,0,0,4,9,3,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step78176 : Forces 13 101 10 [1,0,0,4,0,3,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step78177 : Forces 13 101 10 [1,0,0,4,0,3,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step37065 : Forces 13 101 9 [1,0,0,4,0,3,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step78172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78173⟩, step78174⟩, True.intro⟩, step78175⟩, True.intro⟩, step78176⟩, True.intro⟩, step78177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16622 : Forces 13 101 8 [1,0,0,4,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step37059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37060⟩, step37061⟩, True.intro⟩, step37062⟩, True.intro⟩, step37063⟩, True.intro⟩, step37064⟩, step37065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7625 : Forces 13 101 7 [1,0,0,4,0,3,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16622
  decide +kernel

theorem step37066 : Forces 13 101 9 [1,0,0,4,0,3,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step138475 : Forces 13 101 11 [1,8,0,4,0,3,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138476 : Forces 13 101 11 [1,8,10,4,0,3,0,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step215597 : Forces 13 101 12 [1,8,0,4,10,3,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215598 : Forces 13 101 12 [1,8,11,4,10,3,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step215599 : Forces 13 101 12 [1,8,0,4,10,3,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step215600 : Forces 13 101 12 [1,8,0,4,10,3,0,11,6,0,5,2] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step215601 : Forces 13 101 12 [1,8,0,4,10,3,0,0,6,11,5,2] [] Required := by
  refine collision 3 6 8 10 17 ?_
  decide +kernel

theorem step138477 : Forces 13 101 11 [1,8,0,4,10,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step215597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215599⟩, step215600⟩, True.intro⟩, step215601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138478 : Forces 13 101 11 [1,8,0,4,0,3,10,0,6,0,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e394834418820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step215602 : Forces 13 101 12 [1,8,0,4,0,3,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215603 : Forces 13 101 12 [1,8,11,4,0,3,0,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step215604 : Forces 13 101 12 [1,8,0,4,11,3,0,10,6,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step215605 : Forces 13 101 12 [1,8,0,4,0,3,11,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step215606 : Forces 13 101 12 [1,8,0,4,0,3,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step138479 : Forces 13 101 11 [1,8,0,4,0,3,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step215602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215603⟩, True.intro⟩, step215604⟩, True.intro⟩, step215605⟩, True.intro⟩, True.intro⟩, step215606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138480 : Forces 13 101 11 [1,8,0,4,0,3,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(625,p 0x65324e61e394834418820c2),(625,p 0x55320e61e394824418820c2),(312,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step78178 : Forces 13 101 10 [1,8,0,4,0,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step138475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138476⟩, True.intro⟩, step138477⟩, True.intro⟩, step138478⟩, step138479⟩, True.intro⟩, step138480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37067 : Forces 13 101 9 [1,8,0,4,0,3,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78178
  decide +kernel

theorem step37068 : Forces 13 101 9 [1,0,8,4,0,3,0,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step37069 : Forces 13 101 9 [1,0,0,4,8,3,0,0,6,0,5,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step37070 : Forces 13 101 9 [1,0,0,4,0,3,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(312,p 0x32629254941c4a0c3c72906922082),(626,p 0x32629254941c4a0c3c72904922082),(312,p 0x3262924c941c4a0c3c72904922082),(313,p 0x325a924c941c420c3c72904922082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step37071 : Forces 13 101 9 [1,0,0,4,0,3,0,8,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step37072 : Forces 13 101 9 [1,0,0,4,0,3,0,0,6,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa49cc4472906922082),(555,p 0x9a641cc3c62904922082),(556,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16623 : Forces 13 101 8 [1,0,0,4,0,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step37066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37067⟩, step37068⟩, True.intro⟩, step37069⟩, True.intro⟩, step37070⟩, step37071⟩, True.intro⟩, step37072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7626 : Forces 13 101 7 [1,0,0,4,0,3,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16623
  decide +kernel

theorem step37073 : Forces 13 101 9 [1,0,0,4,0,3,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step138481 : Forces 13 101 11 [1,8,0,4,0,3,0,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138482 : Forces 13 101 11 [1,8,10,4,0,3,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x194d120e61a3148),(1428,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step138483 : Forces 13 101 11 [1,8,0,4,10,3,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138484 : Forces 13 101 11 [1,8,0,4,0,3,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step308407 : Forces 13 101 13 [1,8,0,4,0,3,0,10,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308408 : Forces 13 101 13 [1,8,12,4,0,3,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step308409 : Forces 13 101 13 [1,8,0,4,12,3,0,10,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x52523c739820c6)] ?_
  decide +kernel

theorem step420215 : Forces 13 101 15 [1,8,0,4,0,3,12,10,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420216 : Forces 13 101 15 [1,8,14,4,0,3,12,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step447140 : Forces 13 101 17 [1,8,0,4,14,3,12,10,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447141 : Forces 13 101 17 [1,8,16,4,14,3,12,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step447142 : Forces 13 101 17 [1,8,0,4,14,3,12,10,16,6,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439358 : Forces 13 101 16 [1,8,0,4,14,3,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step447140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420217 : Forces 13 101 15 [1,8,0,4,14,3,12,10,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step439358
  decide +kernel

theorem step420218 : Forces 13 101 15 [1,8,0,4,0,3,12,10,14,6,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step380601 : Forces 13 101 14 [1,8,0,4,0,3,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step420215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420216⟩, True.intro⟩, step420217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308410 : Forces 13 101 13 [1,8,0,4,0,3,12,10,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380601
  decide +kernel

theorem step308411 : Forces 13 101 13 [1,8,0,4,0,3,0,10,12,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step215607 : Forces 13 101 12 [1,8,0,4,0,3,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step308407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308408⟩, True.intro⟩, step308409⟩, True.intro⟩, step308410⟩, True.intro⟩, step308411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138485 : Forces 13 101 11 [1,8,0,4,0,3,0,10,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215607
  decide +kernel

theorem step138486 : Forces 13 101 11 [1,8,0,4,0,3,0,0,10,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x5d320e61e394824418820c2),(385,p 0x55120e61e394824418820c2),(384,p 0x5511ce61a314824418820c2),(385,p 0x9a239cc34629020c6)] ?_
  decide +kernel

theorem step78179 : Forces 13 101 10 [1,8,0,4,0,3,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138482⟩, True.intro⟩, step138483⟩, True.intro⟩, step138484⟩, step138485⟩, step138486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37074 : Forces 13 101 9 [1,8,0,4,0,3,0,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step78179
  decide +kernel

theorem step37075 : Forces 13 101 9 [1,0,8,4,0,3,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1955320e61e314818a3122082),(834,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step37076 : Forces 13 101 9 [1,0,0,4,8,3,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37077 : Forces 13 101 9 [1,0,0,4,0,3,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step78180 : Forces 13 101 10 [1,0,0,4,0,3,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step308412 : Forces 13 101 13 [1,9,0,4,0,3,0,8,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308413 : Forces 13 101 13 [1,9,12,4,0,3,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step420219 : Forces 13 101 15 [1,9,0,4,12,3,0,8,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420220 : Forces 13 101 15 [1,9,14,4,12,3,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step420221 : Forces 13 101 15 [1,9,0,4,12,3,14,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step420222 : Forces 13 101 15 [1,9,0,4,12,3,0,8,14,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x890730739439c834418820c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step380602 : Forces 13 101 14 [1,9,0,4,12,3,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step420219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420221⟩, True.intro⟩, step420222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308414 : Forces 13 101 13 [1,9,0,4,12,3,0,8,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380602
  decide +kernel

theorem step420223 : Forces 13 101 15 [1,9,0,4,0,3,12,8,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420224 : Forces 13 101 15 [1,9,14,4,0,3,12,8,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447143 : Forces 13 101 17 [1,9,0,4,14,3,12,8,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447144 : Forces 13 101 17 [1,9,16,4,14,3,12,8,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step447145 : Forces 13 101 17 [1,9,0,4,14,3,12,8,16,6,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439359 : Forces 13 101 16 [1,9,0,4,14,3,12,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step447143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420225 : Forces 13 101 15 [1,9,0,4,14,3,12,8,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step439359
  decide +kernel

theorem step420226 : Forces 13 101 15 [1,9,0,4,0,3,12,8,14,6,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step380603 : Forces 13 101 14 [1,9,0,4,0,3,12,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step420223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420224⟩, True.intro⟩, step420225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308415 : Forces 13 101 13 [1,9,0,4,0,3,12,8,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380603
  decide +kernel

theorem step308416 : Forces 13 101 13 [1,9,0,4,0,3,0,8,12,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step215608 : Forces 13 101 12 [1,9,0,4,0,3,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step308412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308413⟩, True.intro⟩, step308414⟩, True.intro⟩, step308415⟩, True.intro⟩, step308416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138487 : Forces 13 101 11 [1,9,0,4,0,3,0,8,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215608
  decide +kernel

theorem step78181 : Forces 13 101 10 [1,9,0,4,0,3,0,8,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step138487
  decide +kernel

theorem step78182 : Forces 13 101 10 [1,0,9,4,0,3,0,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step78183 : Forces 13 101 10 [1,0,0,4,9,3,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step78184 : Forces 13 101 10 [1,0,0,4,0,3,9,8,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0xc98940c49c624c44829089a3082),(3,p 0xc98940a49c4a4c4482906922082),(1,p 0x4a5234629048a1082),(10,p 0x38a1082)] ?_
  decide +kernel

theorem step78185 : Forces 13 101 10 [1,0,0,4,0,3,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37078 : Forces 13 101 9 [1,0,0,4,0,3,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step78180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78181⟩, step78182⟩, True.intro⟩, step78183⟩, True.intro⟩, step78184⟩, True.intro⟩, step78185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37079 : Forces 13 101 9 [1,0,0,4,0,3,0,0,8,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa49cc4472906922082),(555,p 0x9a641cc3c62904922082),(556,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16624 : Forces 13 101 8 [1,0,0,4,0,3,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step37073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37074⟩, step37075⟩, True.intro⟩, step37076⟩, True.intro⟩, step37077⟩, step37078⟩, step37079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7627 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16624
  decide +kernel

theorem step2998 : Forces 13 101 6 [1,0,0,0,4,3,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc20e51e5962882),(1,p 0x32cb29a641cc1ce51a4922082),(1,p 0x196534d11ce61638e1882)] ?_
  decide +kernel

end Pure13L101
