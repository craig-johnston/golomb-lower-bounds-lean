import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4657 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step4658 : Forces 13 101 7 [1,6,0,2,0,0,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4659 : Forces 13 101 7 [1,0,6,2,0,0,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(200,p 0x659312832ca2414820a3162882),(57,p 0x65931282a9a241481ca3162882),(28,p 0x6592d282699e314818a3162882),(376,p 0x6592d282699a314818a3162882),(29,p 0x65729282699a314818a3122082),(33,p 0x65525282699a294814a3122082),(723,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step4660 : Forces 13 101 7 [1,0,0,2,6,0,0,5,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step25179 : Forces 13 101 9 [1,0,0,2,0,6,0,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step107603 : Forces 13 101 11 [1,8,0,2,0,6,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107604 : Forces 13 101 11 [1,8,10,2,0,6,0,5,0,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step107605 : Forces 13 101 11 [1,8,0,2,10,6,0,5,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step173899 : Forces 13 101 12 [1,8,0,2,0,6,10,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173900 : Forces 13 101 12 [1,8,11,2,0,6,10,5,0,0,3,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step173901 : Forces 13 101 12 [1,8,0,2,11,6,10,5,0,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step173902 : Forces 13 101 12 [1,8,0,2,0,6,10,5,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step262159 : Forces 13 101 13 [1,8,0,2,0,6,10,5,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262160 : Forces 13 101 13 [1,8,12,2,0,6,10,5,0,11,3,4] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262161 : Forces 13 101 13 [1,8,0,2,12,6,10,5,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step262162 : Forces 13 101 13 [1,8,0,2,0,6,10,5,12,11,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step173903 : Forces 13 101 12 [1,8,0,2,0,6,10,5,0,11,3,4] [] Required := by
  refine splitGap ?_ step262159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262160⟩, True.intro⟩, step262161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107606 : Forces 13 101 11 [1,8,0,2,0,6,10,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step173899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173900⟩, True.intro⟩, step173901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173902⟩, step173903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107607 : Forces 13 101 11 [1,8,0,2,0,6,0,5,10,0,3,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a41524e622414834518828c2),(1,p 0x19314916a41324e61a31482c418820c2),(1,p 0xc96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step173904 : Forces 13 101 12 [1,8,0,2,0,6,0,5,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173905 : Forces 13 101 12 [1,8,11,2,0,6,0,5,0,10,3,4] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step173906 : Forces 13 101 12 [1,8,0,2,11,6,0,5,0,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step173907 : Forces 13 101 12 [1,8,0,2,0,6,11,5,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step173908 : Forces 13 101 12 [1,8,0,2,0,6,0,5,11,10,3,4] [] Required := by
  refine priced 25 [(1,p 0x1324e622394834418820c2),(1,p 0x1120e61e394824418820c2),(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step107608 : Forces 13 101 11 [1,8,0,2,0,6,0,5,0,10,3,4] [] Required := by
  refine splitGap ?_ step173904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173905⟩, True.intro⟩, step173906⟩, True.intro⟩, step173907⟩, True.intro⟩, step173908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55745 : Forces 13 101 10 [1,8,0,2,0,6,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step107603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107604⟩, True.intro⟩, step107605⟩, True.intro⟩, step107606⟩, True.intro⟩, step107607⟩, step107608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25180 : Forces 13 101 9 [1,8,0,2,0,6,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step55745
  decide +kernel

theorem step25181 : Forces 13 101 9 [1,0,8,2,0,6,0,5,0,0,3,4] [] Required := by
  refine priced 9999 [(163,p 0x32c98941930e626414820a31a3082),(338,p 0x32c98941324e61e314818a3122082),(351,p 0x32b92941320e61a314818a3122082),(689,p 0x32a92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step25182 : Forces 13 101 9 [1,0,0,2,8,6,0,5,0,0,3,4] [] Required := by
  refine priced 61 [(1,p 0x32c98941524e610728839069a3082),(3,p 0x32c98941524e61072883906962882),(1,p 0x32c98941324e61072883906962882),(1,p 0x32c96941120e61072873905962882)] ?_
  decide +kernel

theorem step25183 : Forces 13 101 9 [1,0,0,2,0,6,8,5,0,0,3,4] [] Required := by
  refine priced 10002 [(714,p 0x32c98940a49c4a4c4482906922082),(715,p 0xcaa4a503462904922082)] ?_
  decide +kernel

theorem step25184 : Forces 13 101 9 [1,0,0,2,0,6,0,5,8,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step55746 : Forces 13 101 10 [1,0,0,2,0,6,0,5,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step262163 : Forces 13 101 13 [1,9,0,2,0,6,0,5,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262164 : Forces 13 101 13 [1,9,12,2,0,6,0,5,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step262165 : Forces 13 101 13 [1,9,0,2,12,6,0,5,0,8,3,4] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step353092 : Forces 13 101 14 [1,9,0,2,0,6,12,5,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353093 : Forces 13 101 14 [1,9,13,2,0,6,12,5,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353094 : Forces 13 101 14 [1,9,0,2,13,6,12,5,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353095 : Forces 13 101 14 [1,9,0,2,0,6,12,5,13,8,3,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step262166 : Forces 13 101 13 [1,9,0,2,0,6,12,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step353092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353093⟩, True.intro⟩, step353094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262167 : Forces 13 101 13 [1,9,0,2,0,6,0,5,12,8,3,4] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step173909 : Forces 13 101 12 [1,9,0,2,0,6,0,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step262163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262164⟩, True.intro⟩, step262165⟩, True.intro⟩, step262166⟩, True.intro⟩, step262167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107609 : Forces 13 101 11 [1,9,0,2,0,6,0,5,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step173909
  decide +kernel

theorem step55747 : Forces 13 101 10 [1,9,0,2,0,6,0,5,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step107609
  decide +kernel

theorem step55748 : Forces 13 101 10 [1,0,9,2,0,6,0,5,0,8,3,4] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step55749 : Forces 13 101 10 [1,0,0,2,9,6,0,5,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step55750 : Forces 13 101 10 [1,0,0,2,0,6,9,5,0,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step55751 : Forces 13 101 10 [1,0,0,2,0,6,0,5,9,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25185 : Forces 13 101 9 [1,0,0,2,0,6,0,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step55746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55747⟩, step55748⟩, True.intro⟩, step55749⟩, True.intro⟩, step55750⟩, True.intro⟩, step55751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11393 : Forces 13 101 8 [1,0,0,2,0,6,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step25179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25180⟩, step25181⟩, True.intro⟩, step25182⟩, True.intro⟩, step25183⟩, True.intro⟩, step25184⟩, step25185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4661 : Forces 13 101 7 [1,0,0,2,0,6,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11393
  decide +kernel

theorem step4662 : Forces 13 101 7 [1,0,0,2,0,0,6,5,0,0,3,4] [] Required := by
  refine priced 10000 [(769,p 0x65931281693934482906962882),(385,p 0x3299294112c52904922082),(192,p 0x5a9418c60a1082),(192,p 0x18c60a1082),(385,p 0xa1082)] ?_
  decide +kernel

theorem step4663 : Forces 13 101 7 [1,0,0,2,0,0,0,5,6,0,3,4] [] Required := by
  refine priced 10000 [(806,p 0x64c52462904d34472905962882),(162,p 0x64c52462904d33c72905922082),(161,p 0x64c5245a904d33462905922082),(242,p 0x44631848a1082),(242,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4664 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,6,3,4] [] Required := by
  refine priced 10003 [(455,p 0x3262505d34482906962882),(545,p 0x325a504513462905922082),(727,p 0x4a5244f2c529048a1082),(182,p 0x3cd2c529038a1082),(636,p 0x18c60a1082)] ?_
  decide +kernel

theorem step1672 : Forces 13 101 6 [1,0,0,2,0,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step4657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4658⟩, step4659⟩, True.intro⟩, step4660⟩, step4661⟩, step4662⟩, True.intro⟩, step4663⟩, step4664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1673 : Forces 13 101 6 [1,0,0,2,0,0,0,0,5,0,3,4] [] Required := by
  refine priced 10000 [(303,p 0xc98a4995533c72906962882),(152,p 0xc98a4994d33c72905962882),(151,p 0xc98a4974d33c72905962882),(152,p 0xc98a4974d33c72905922082),(454,p 0xc98a4954d33c72905922082),(758,p 0xa1082)] ?_
  decide +kernel

theorem step1674 : Forces 13 101 6 [1,0,0,2,0,0,0,0,0,5,3,4] [] Required := by
  refine priced 10001 [(669,p 0x6574d13c72905922082),(158,p 0x6574d13c62905922082),(275,p 0x6574513462905922082),(158,p 0x6534513462904922082),(669,p 0x4d144f2c529048a1082),(40,p 0x4513cb14a40a1082),(472,p 0x44f34b14a40a1082),(39,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step481 : Forces 13 101 5 [1,0,0,2,0,0,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594d34472905962882),(1,p 0x6596534d13c62904922082),(1,p 0x6594d344f34529038e1882)] ?_
  decide +kernel

theorem step4665 : Forces 13 101 7 [1,4,0,2,0,0,0,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step4666 : Forces 13 101 7 [1,4,6,2,0,0,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step4667 : Forces 13 101 7 [1,4,0,2,6,0,0,0,0,0,0,3] [] Required := by
  refine priced 10005 [(152,p 0x196596554c8314418834618830c2),(151,p 0x1965965544831441882c518828c2),(152,p 0x1965965544831439882c518828c2),(151,p 0x196595d344831439882c518828c2),(455,p 0x1965955344731439882c518828c2),(909,p 0x32aa689e318c),(151,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step11394 : Forces 13 101 8 [1,4,0,2,0,6,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step11395 : Forces 13 101 8 [1,4,7,2,0,6,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step11396 : Forces 13 101 8 [1,4,0,2,7,6,0,0,0,0,0,3] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step25186 : Forces 13 101 9 [1,4,0,2,0,6,7,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step25187 : Forces 13 101 9 [1,4,8,2,0,6,7,0,0,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step25188 : Forces 13 101 9 [1,4,0,2,8,6,7,0,0,0,0,3] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step55752 : Forces 13 101 10 [1,4,0,2,0,6,7,8,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55753 : Forces 13 101 10 [1,4,9,2,0,6,7,8,0,0,0,3] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step55754 : Forces 13 101 10 [1,4,0,2,9,6,7,8,0,0,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step55755 : Forces 13 101 10 [1,4,0,2,0,6,7,8,9,0,0,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step55756 : Forces 13 101 10 [1,4,0,2,0,6,7,8,0,9,0,3] [] Required := by
  refine priced 10000 [(526,p 0x3262d464c4a0524e292622414834518828c2),(263,p 0x3262d464a4a04a4e25261e394824418820c2),(527,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step107610 : Forces 13 101 11 [1,4,0,2,0,6,7,8,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107611 : Forces 13 101 11 [1,4,10,2,0,6,7,8,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107612 : Forces 13 101 11 [1,4,0,2,10,6,7,8,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107613 : Forces 13 101 11 [1,4,0,2,0,6,7,8,10,0,9,3] [] Required := by
  refine priced 10003 [(286,p 0x64c5246290294722414834518828c2),(285,p 0x3262922d481e39482c418820c2),(286,p 0x32629229481e394824418820c2),(572,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step173910 : Forces 13 101 12 [1,4,0,2,0,6,7,8,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173911 : Forces 13 101 12 [1,4,11,2,0,6,7,8,0,10,9,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step173912 : Forces 13 101 12 [1,4,0,2,11,6,7,8,0,10,9,3] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step173913 : Forces 13 101 12 [1,4,0,2,0,6,7,8,11,10,9,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107614 : Forces 13 101 11 [1,4,0,2,0,6,7,8,0,10,9,3] [] Required := by
  refine splitGap ?_ step173910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173911⟩, True.intro⟩, step173912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55757 : Forces 13 101 10 [1,4,0,2,0,6,7,8,0,0,9,3] [] Required := by
  refine splitGap ?_ step107610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107611⟩, True.intro⟩, step107612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107613⟩, step107614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25189 : Forces 13 101 9 [1,4,0,2,0,6,7,8,0,0,0,3] [] Required := by
  refine splitGap ?_ step55752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55753⟩, True.intro⟩, step55754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55755⟩, step55756⟩, step55757⟩, True.intro⟩
  decide +kernel

theorem step25190 : Forces 13 101 9 [1,4,0,2,0,6,7,0,8,0,0,3] [] Required := by
  refine priced 10002 [(204,p 0x65931492a520e25062239483c618830c2),(1020,p 0x65931492a4a0e25061e394824418820c2),(205,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55758 : Forces 13 101 10 [1,4,0,2,0,6,7,0,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55759 : Forces 13 101 10 [1,4,9,2,0,6,7,0,0,8,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step55760 : Forces 13 101 10 [1,4,0,2,9,6,7,0,0,8,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step55761 : Forces 13 101 10 [1,4,0,2,0,6,7,9,0,8,0,3] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step55762 : Forces 13 101 10 [1,4,0,2,0,6,7,0,9,8,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107615 : Forces 13 101 11 [1,4,0,2,0,6,7,0,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107616 : Forces 13 101 11 [1,4,10,2,0,6,7,0,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107617 : Forces 13 101 11 [1,4,0,2,10,6,7,0,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107618 : Forces 13 101 11 [1,4,0,2,0,6,7,10,0,8,9,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107619 : Forces 13 101 11 [1,4,0,2,0,6,7,0,10,8,9,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55763 : Forces 13 101 10 [1,4,0,2,0,6,7,0,0,8,9,3] [] Required := by
  refine splitGap ?_ step107615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107616⟩, True.intro⟩, step107617⟩, True.intro⟩, True.intro⟩, step107618⟩, step107619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25191 : Forces 13 101 9 [1,4,0,2,0,6,7,0,0,8,0,3] [] Required := by
  refine splitGap ?_ step55758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55759⟩, True.intro⟩, step55760⟩, True.intro⟩, True.intro⟩, step55761⟩, step55762⟩, True.intro⟩, step55763⟩, True.intro⟩
  decide +kernel

theorem step55764 : Forces 13 101 10 [1,4,0,2,0,6,7,0,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55765 : Forces 13 101 10 [1,4,9,2,0,6,7,0,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55766 : Forces 13 101 10 [1,4,0,2,9,6,7,0,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107620 : Forces 13 101 11 [1,4,0,2,0,6,7,9,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107621 : Forces 13 101 11 [1,4,10,2,0,6,7,9,0,0,8,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step107622 : Forces 13 101 11 [1,4,0,2,10,6,7,9,0,0,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step107623 : Forces 13 101 11 [1,4,0,2,0,6,7,9,10,0,8,3] [] Required := by
  refine priced 10005 [(159,p 0xc98a48c520628e29462649483c718838c2),(952,p 0x32629229481e394824418820c2),(318,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step262168 : Forces 13 101 13 [1,4,0,2,0,6,7,9,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262169 : Forces 13 101 13 [1,4,12,2,0,6,7,9,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262170 : Forces 13 101 13 [1,4,0,2,12,6,7,9,0,10,8,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262171 : Forces 13 101 13 [1,4,0,2,0,6,7,9,12,10,8,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step173914 : Forces 13 101 12 [1,4,0,2,0,6,7,9,0,10,8,3] [] Required := by
  refine splitGap ?_ step262168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262169⟩, True.intro⟩, step262170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107624 : Forces 13 101 11 [1,4,0,2,0,6,7,9,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step173914
  decide +kernel

theorem step55767 : Forces 13 101 10 [1,4,0,2,0,6,7,9,0,0,8,3] [] Required := by
  refine splitGap ?_ step107620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107621⟩, True.intro⟩, step107622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107623⟩, step107624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55768 : Forces 13 101 10 [1,4,0,2,0,6,7,0,9,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step107625 : Forces 13 101 11 [1,4,0,2,0,6,7,0,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107626 : Forces 13 101 11 [1,4,10,2,0,6,7,0,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107627 : Forces 13 101 11 [1,4,0,2,10,6,7,0,0,9,8,3] [] Required := by
  refine priced 10002 [(417,p 0x6572507128308414420834518828c2),(833,p 0x194c941c420c2c418820c2),(1250,p 0x264210),(417,p 0x4210)] ?_
  decide +kernel

theorem step107628 : Forces 13 101 11 [1,4,0,2,0,6,7,10,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107629 : Forces 13 101 11 [1,4,0,2,0,6,7,0,10,9,8,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55769 : Forces 13 101 10 [1,4,0,2,0,6,7,0,0,9,8,3] [] Required := by
  refine splitGap ?_ step107625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107626⟩, True.intro⟩, step107627⟩, True.intro⟩, True.intro⟩, step107628⟩, step107629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25192 : Forces 13 101 9 [1,4,0,2,0,6,7,0,0,0,8,3] [] Required := by
  refine splitGap ?_ step55764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55765⟩, True.intro⟩, step55766⟩, True.intro⟩, True.intro⟩, step55767⟩, step55768⟩, step55769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11397 : Forces 13 101 8 [1,4,0,2,0,6,7,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step25186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25187⟩, True.intro⟩, step25188⟩, True.intro⟩, True.intro⟩, step25189⟩, step25190⟩, step25191⟩, step25192⟩, True.intro⟩
  decide +kernel

theorem step25193 : Forces 13 101 9 [1,4,0,2,0,6,0,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25194 : Forces 13 101 9 [1,4,8,2,0,6,0,7,0,0,0,3] [] Required := by
  refine priced 10003 [(198,p 0x65964c4a0c96731120a41051862883142),(39,p 0x65964c4a0b92730f1ca40e51852882942),(237,p 0x65964b4a0a90730f18a40c51852882942),(40,p 0x196592d282641cc3c62903146),(277,p 0x1965925282641cc3c62902946),(39,p 0x1965925282641cc3462902946),(296,p 0x1965525282241cc3452902946),(317,p 0xcb2a92941120e61a2948)] ?_
  decide +kernel

theorem step25195 : Forces 13 101 9 [1,4,0,2,8,6,0,7,0,0,0,3] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step55770 : Forces 13 101 10 [1,4,0,2,0,6,8,7,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55771 : Forces 13 101 10 [1,4,9,2,0,6,8,7,0,0,0,3] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step55772 : Forces 13 101 10 [1,4,0,2,9,6,8,7,0,0,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step55773 : Forces 13 101 10 [1,4,0,2,0,6,8,7,9,0,0,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step55774 : Forces 13 101 10 [1,4,0,2,0,6,8,7,0,9,0,3] [] Required := by
  refine priced 10000 [(526,p 0x3262d464c4a0524e292622414834518828c2),(263,p 0x3262d464a4a04a4e25261e394824418820c2),(527,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step107630 : Forces 13 101 11 [1,4,0,2,0,6,8,7,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107631 : Forces 13 101 11 [1,4,10,2,0,6,8,7,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107632 : Forces 13 101 11 [1,4,0,2,10,6,8,7,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107633 : Forces 13 101 11 [1,4,0,2,0,6,8,7,10,0,9,3] [] Required := by
  refine priced 10005 [(159,p 0xc98a48c520628e29462649483c718838c2),(952,p 0x32629229481e394824418820c2),(318,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step173915 : Forces 13 101 12 [1,4,0,2,0,6,8,7,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173916 : Forces 13 101 12 [1,4,11,2,0,6,8,7,0,10,9,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step173917 : Forces 13 101 12 [1,4,0,2,11,6,8,7,0,10,9,3] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step173918 : Forces 13 101 12 [1,4,0,2,0,6,8,7,11,10,9,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step107634 : Forces 13 101 11 [1,4,0,2,0,6,8,7,0,10,9,3] [] Required := by
  refine splitGap ?_ step173915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173916⟩, True.intro⟩, step173917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55775 : Forces 13 101 10 [1,4,0,2,0,6,8,7,0,0,9,3] [] Required := by
  refine splitGap ?_ step107630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107631⟩, True.intro⟩, step107632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107633⟩, step107634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25196 : Forces 13 101 9 [1,4,0,2,0,6,8,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step55770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55771⟩, True.intro⟩, step55772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55773⟩, step55774⟩, step55775⟩, True.intro⟩
  decide +kernel

theorem step25197 : Forces 13 101 9 [1,4,0,2,0,6,0,7,8,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(555,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step55776 : Forces 13 101 10 [1,4,0,2,0,6,0,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55777 : Forces 13 101 10 [1,4,9,2,0,6,0,7,0,8,0,3] [] Required := by
  refine priced 10003 [(198,p 0x3262d464c4a0c96731120a41051862883142),(39,p 0x3262d464c4a0b92730f1ca40e51852882942),(237,p 0x3262d464b4a0a90730f18a40c51852882942),(40,p 0xc98b5192d282641cc3c62903146),(277,p 0xc98b51925282641cc3c62902946),(39,p 0xc98b51925282641cc3462902946),(296,p 0xc98b51525282241cc3452902946),(317,p 0x64c5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step55778 : Forces 13 101 10 [1,4,0,2,9,6,0,7,0,8,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step55779 : Forces 13 101 10 [1,4,0,2,0,6,9,7,0,8,0,3] [] Required := by
  refine priced 10001 [(625,p 0x3262d464c4a0524e292622414834518828c2),(313,p 0x19316a2a525025271a314824418820c2),(312,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step55780 : Forces 13 101 10 [1,4,0,2,0,6,0,7,9,8,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107635 : Forces 13 101 11 [1,4,0,2,0,6,0,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107636 : Forces 13 101 11 [1,4,10,2,0,6,0,7,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107637 : Forces 13 101 11 [1,4,0,2,10,6,0,7,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107638 : Forces 13 101 11 [1,4,0,2,0,6,10,7,0,8,9,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107639 : Forces 13 101 11 [1,4,0,2,0,6,0,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step55781 : Forces 13 101 10 [1,4,0,2,0,6,0,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step107635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107636⟩, True.intro⟩, step107637⟩, True.intro⟩, step107638⟩, True.intro⟩, step107639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25198 : Forces 13 101 9 [1,4,0,2,0,6,0,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step55776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55777⟩, True.intro⟩, step55778⟩, True.intro⟩, step55779⟩, True.intro⟩, step55780⟩, True.intro⟩, step55781⟩, True.intro⟩
  decide +kernel

theorem step55782 : Forces 13 101 10 [1,4,0,2,0,6,0,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55783 : Forces 13 101 10 [1,4,9,2,0,6,0,7,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55784 : Forces 13 101 10 [1,4,0,2,9,6,0,7,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107640 : Forces 13 101 11 [1,4,0,2,0,6,9,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107641 : Forces 13 101 11 [1,4,10,2,0,6,9,7,0,0,8,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step107642 : Forces 13 101 11 [1,4,0,2,10,6,9,7,0,0,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step262172 : Forces 13 101 13 [1,4,0,2,0,6,9,7,10,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262173 : Forces 13 101 13 [1,4,12,2,0,6,9,7,10,0,8,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262174 : Forces 13 101 13 [1,4,0,2,12,6,9,7,10,0,8,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262175 : Forces 13 101 13 [1,4,0,2,0,6,9,7,10,12,8,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step173919 : Forces 13 101 12 [1,4,0,2,0,6,9,7,10,0,8,3] [] Required := by
  refine splitGap ?_ step262172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262173⟩, True.intro⟩, step262174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107643 : Forces 13 101 11 [1,4,0,2,0,6,9,7,10,0,8,3] [] Required := by
  refine advance 10 12 ?_ step173919
  decide +kernel

theorem step262176 : Forces 13 101 13 [1,4,0,2,0,6,9,7,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262177 : Forces 13 101 13 [1,4,12,2,0,6,9,7,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262178 : Forces 13 101 13 [1,4,0,2,12,6,9,7,0,10,8,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262179 : Forces 13 101 13 [1,4,0,2,0,6,9,7,12,10,8,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step173920 : Forces 13 101 12 [1,4,0,2,0,6,9,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step262176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262177⟩, True.intro⟩, step262178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107644 : Forces 13 101 11 [1,4,0,2,0,6,9,7,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step173920
  decide +kernel

theorem step55785 : Forces 13 101 10 [1,4,0,2,0,6,9,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step107640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107641⟩, True.intro⟩, step107642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107643⟩, step107644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107645 : Forces 13 101 11 [1,4,0,2,0,6,0,7,9,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107646 : Forces 13 101 11 [1,4,10,2,0,6,0,7,9,0,8,3] [] Required := by
  refine collision 1 4 7 9 16 ?_
  decide +kernel

theorem step107647 : Forces 13 101 11 [1,4,0,2,10,6,0,7,9,0,8,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step107648 : Forces 13 101 11 [1,4,0,2,0,6,10,7,9,0,8,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step107649 : Forces 13 101 11 [1,4,0,2,0,6,0,7,9,10,8,3] [] Required := by
  refine priced 33 [(2,p 0x1524e622414834518828c2),(1,p 0x1324e61a31482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step55786 : Forces 13 101 10 [1,4,0,2,0,6,0,7,9,0,8,3] [] Required := by
  refine splitGap ?_ step107645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107646⟩, True.intro⟩, step107647⟩, True.intro⟩, step107648⟩, True.intro⟩, True.intro⟩, step107649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107650 : Forces 13 101 11 [1,4,0,2,0,6,0,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107651 : Forces 13 101 11 [1,4,10,2,0,6,0,7,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107652 : Forces 13 101 11 [1,4,0,2,10,6,0,7,0,9,8,3] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step107653 : Forces 13 101 11 [1,4,0,2,0,6,10,7,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107654 : Forces 13 101 11 [1,4,0,2,0,6,0,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step55787 : Forces 13 101 10 [1,4,0,2,0,6,0,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step107650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107651⟩, True.intro⟩, step107652⟩, True.intro⟩, step107653⟩, True.intro⟩, step107654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25199 : Forces 13 101 9 [1,4,0,2,0,6,0,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step55782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55783⟩, True.intro⟩, step55784⟩, True.intro⟩, step55785⟩, True.intro⟩, step55786⟩, step55787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11398 : Forces 13 101 8 [1,4,0,2,0,6,0,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25194⟩, True.intro⟩, step25195⟩, True.intro⟩, step25196⟩, True.intro⟩, step25197⟩, step25198⟩, step25199⟩, True.intro⟩
  decide +kernel

theorem step25200 : Forces 13 101 9 [1,4,0,2,0,6,0,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25201 : Forces 13 101 9 [1,4,8,2,0,6,0,0,7,0,0,3] [] Required := by
  refine priced 10000 [(400,p 0x65931492aa92730f1ca40c51862882942),(133,p 0xcb2629255320e61e3148),(400,p 0xcb25a925511ce61a3148),(134,p 0xcb25a924d11ce61a3148),(733,p 0x3262944d11ce61a2948),(600,p 0xc94a513447398294a)] ?_
  decide +kernel

theorem step25202 : Forces 13 101 9 [1,4,0,2,8,6,0,0,7,0,0,3] [] Required := by
  refine priced 10001 [(455,p 0x659314932a92730839441c83c618830c2),(454,p 0x659314932992730839439c82c518828c2),(455,p 0x64a52839ce)] ?_
  decide +kernel

theorem step25203 : Forces 13 101 9 [1,4,0,2,0,6,8,0,7,0,0,3] [] Required := by
  refine priced 10002 [(204,p 0x65931492a520e25062239483c618830c2),(1020,p 0x65931492a4a0e25061e394824418820c2),(205,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25204 : Forces 13 101 9 [1,4,0,2,0,6,0,8,7,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(555,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step25205 : Forces 13 101 9 [1,4,0,2,0,6,0,0,7,8,0,3] [] Required := by
  refine priced 10002 [(84,p 0x64c5a862d265728e622414834518828c2),(336,p 0x64c5a862d265524e61e394834518828c2),(84,p 0x64c5a862d265524e61e39482c418820c2),(84,p 0x64c5a862d25d320e61e39482c418820c2),(588,p 0x64c5a862d255320e61e39482c418820c2),(85,p 0x64c5a862d255320e61a314824418820c2)] ?_
  decide +kernel

theorem step55788 : Forces 13 101 10 [1,4,0,2,0,6,0,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55789 : Forces 13 101 10 [1,4,9,2,0,6,0,0,7,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55790 : Forces 13 101 10 [1,4,0,2,9,6,0,0,7,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55791 : Forces 13 101 10 [1,4,0,2,0,6,9,0,7,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step107655 : Forces 13 101 11 [1,4,0,2,0,6,0,9,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107656 : Forces 13 101 11 [1,4,10,2,0,6,0,9,7,0,8,3] [] Required := by
  refine collision 1 4 7 9 16 ?_
  decide +kernel

theorem step107657 : Forces 13 101 11 [1,4,0,2,10,6,0,9,7,0,8,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step107658 : Forces 13 101 11 [1,4,0,2,0,6,10,9,7,0,8,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step107659 : Forces 13 101 11 [1,4,0,2,0,6,0,9,7,10,8,3] [] Required := by
  refine priced 33 [(2,p 0x1524e622414834518828c2),(1,p 0x1324e61a31482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step55792 : Forces 13 101 10 [1,4,0,2,0,6,0,9,7,0,8,3] [] Required := by
  refine splitGap ?_ step107655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107656⟩, True.intro⟩, step107657⟩, True.intro⟩, step107658⟩, True.intro⟩, True.intro⟩, step107659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55793 : Forces 13 101 10 [1,4,0,2,0,6,0,0,7,9,8,3] [] Required := by
  refine priced 9999 [(323,p 0x65524e61e394834518828c2),(322,p 0x65324e61e39482c418820c2),(645,p 0x55320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25206 : Forces 13 101 9 [1,4,0,2,0,6,0,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step55788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55789⟩, True.intro⟩, step55790⟩, True.intro⟩, step55791⟩, step55792⟩, True.intro⟩, step55793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11399 : Forces 13 101 8 [1,4,0,2,0,6,0,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step25200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25201⟩, True.intro⟩, step25202⟩, True.intro⟩, step25203⟩, step25204⟩, True.intro⟩, step25205⟩, step25206⟩, True.intro⟩
  decide +kernel

end Pure13L101
