import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8162 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step8163 : Forces 13 101 7 [1,6,0,4,0,0,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8164 : Forces 13 101 7 [1,0,6,4,0,0,0,3,0,0,5,2] [] Required := by
  refine priced 10002 [(98,p 0x659312832aa2414820a3162882),(196,p 0x65931282a9a241481ca3162882),(833,p 0x65729282689a314814a3122082),(148,p 0x65525282689a314814a3122082),(294,p 0x65525282289a294814a3122082),(196,p 0x318c)] ?_
  decide +kernel

theorem step8165 : Forces 13 101 7 [1,0,0,4,6,0,0,3,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step39190 : Forces 13 101 9 [1,0,0,4,0,6,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step142687 : Forces 13 101 11 [1,8,0,4,0,6,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220767 : Forces 13 101 12 [1,8,10,4,0,6,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step220768 : Forces 13 101 12 [1,8,10,4,11,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step220769 : Forces 13 101 12 [1,8,10,4,0,6,11,3,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step220770 : Forces 13 101 12 [1,8,10,4,0,6,0,3,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step220771 : Forces 13 101 12 [1,8,10,4,0,6,0,3,0,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step142688 : Forces 13 101 11 [1,8,10,4,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220768⟩, True.intro⟩, step220769⟩, True.intro⟩, step220770⟩, step220771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142689 : Forces 13 101 11 [1,8,0,4,10,6,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730839441c834618830c2),(454,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step220772 : Forces 13 101 12 [1,8,0,4,0,6,10,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220773 : Forces 13 101 12 [1,8,11,4,0,6,10,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step220774 : Forces 13 101 12 [1,8,0,4,11,6,10,3,0,0,5,2] [] Required := by
  refine priced 9998 [(339,p 0xcb2625031271893094944a4844718838c2),(169,p 0x32c96940949c4a4c3c618830c2),(1187,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step314059 : Forces 13 101 13 [1,8,0,4,0,6,10,3,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314060 : Forces 13 101 13 [1,8,12,4,0,6,10,3,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step314061 : Forces 13 101 13 [1,8,0,4,12,6,10,3,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step314062 : Forces 13 101 13 [1,8,0,4,0,6,10,3,11,12,5,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step220775 : Forces 13 101 12 [1,8,0,4,0,6,10,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step314059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314060⟩, True.intro⟩, step314061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220776 : Forces 13 101 12 [1,8,0,4,0,6,10,3,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step142690 : Forces 13 101 11 [1,8,0,4,0,6,10,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220773⟩, True.intro⟩, step220774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220775⟩, step220776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220777 : Forces 13 101 12 [1,8,0,4,0,6,0,3,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314063 : Forces 13 101 13 [1,8,11,4,0,6,0,3,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314064 : Forces 13 101 13 [1,8,11,4,12,6,0,3,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step314065 : Forces 13 101 13 [1,8,11,4,0,6,12,3,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step314066 : Forces 13 101 13 [1,8,11,4,0,6,0,3,10,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step220778 : Forces 13 101 12 [1,8,11,4,0,6,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step314063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314064⟩, True.intro⟩, step314065⟩, True.intro⟩, True.intro⟩, step314066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220779 : Forces 13 101 12 [1,8,0,4,11,6,0,3,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839441c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step314067 : Forces 13 101 13 [1,8,0,4,0,6,11,3,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314068 : Forces 13 101 13 [1,8,12,4,0,6,11,3,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step314069 : Forces 13 101 13 [1,8,0,4,12,6,11,3,10,0,5,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step314070 : Forces 13 101 13 [1,8,0,4,0,6,11,3,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step220780 : Forces 13 101 12 [1,8,0,4,0,6,11,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step314067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314068⟩, True.intro⟩, step314069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220781 : Forces 13 101 12 [1,8,0,4,0,6,0,3,10,11,5,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step142691 : Forces 13 101 11 [1,8,0,4,0,6,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step220777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220778⟩, True.intro⟩, step220779⟩, True.intro⟩, step220780⟩, True.intro⟩, True.intro⟩, step220781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220782 : Forces 13 101 12 [1,8,0,4,0,6,0,3,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220783 : Forces 13 101 12 [1,8,11,4,0,6,0,3,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step220784 : Forces 13 101 12 [1,8,0,4,11,6,0,3,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step220785 : Forces 13 101 12 [1,8,0,4,0,6,11,3,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220786 : Forces 13 101 12 [1,8,0,4,0,6,0,3,11,10,5,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step142692 : Forces 13 101 11 [1,8,0,4,0,6,0,3,0,10,5,2] [] Required := by
  refine splitGap ?_ step220782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220783⟩, True.intro⟩, step220784⟩, True.intro⟩, step220785⟩, True.intro⟩, step220786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81890 : Forces 13 101 10 [1,8,0,4,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142688⟩, True.intro⟩, step142689⟩, True.intro⟩, step142690⟩, True.intro⟩, step142691⟩, step142692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39191 : Forces 13 101 9 [1,8,0,4,0,6,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step81890
  decide +kernel

theorem step81891 : Forces 13 101 10 [1,0,8,4,0,6,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step81892 : Forces 13 101 10 [1,9,8,4,0,6,0,3,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x65729282641cc3462902946),(1,p 0x65525282641cc3462902946)] ?_
  decide +kernel

theorem step81893 : Forces 13 101 10 [1,0,8,4,9,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81894 : Forces 13 101 10 [1,0,8,4,0,6,9,3,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step81895 : Forces 13 101 10 [1,0,8,4,0,6,0,3,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step142693 : Forces 13 101 11 [1,0,8,4,0,6,0,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step142694 : Forces 13 101 11 [1,10,8,4,0,6,0,3,0,9,5,2] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step142695 : Forces 13 101 11 [1,0,8,4,10,6,0,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step142696 : Forces 13 101 11 [1,0,8,4,0,6,10,3,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step142697 : Forces 13 101 11 [1,0,8,4,0,6,0,3,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step81896 : Forces 13 101 10 [1,0,8,4,0,6,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step142693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142694⟩, True.intro⟩, True.intro⟩, step142695⟩, True.intro⟩, step142696⟩, True.intro⟩, step142697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39192 : Forces 13 101 9 [1,0,8,4,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81892⟩, True.intro⟩, True.intro⟩, step81893⟩, True.intro⟩, step81894⟩, True.intro⟩, step81895⟩, step81896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39193 : Forces 13 101 9 [1,0,0,4,8,6,0,3,0,0,5,2] [] Required := by
  refine priced 9999 [(595,p 0x32c98941324e610728839069a3082),(357,p 0x32c98941324e61072883906922082),(238,p 0xc92948f1ce60a1082),(239,p 0x1925290a1082)] ?_
  decide +kernel

theorem step81897 : Forces 13 101 10 [1,0,0,4,0,6,8,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step314071 : Forces 13 101 13 [1,9,0,4,0,6,8,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step314072 : Forces 13 101 13 [1,9,12,4,0,6,8,3,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step314073 : Forces 13 101 13 [1,9,0,4,12,6,8,3,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step314074 : Forces 13 101 13 [1,9,0,4,0,6,8,3,12,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a48c520628e31462649483c618830c2),(454,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step314075 : Forces 13 101 13 [1,9,0,4,0,6,8,3,0,12,5,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step220787 : Forces 13 101 12 [1,9,0,4,0,6,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314072⟩, True.intro⟩, step314073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314074⟩, step314075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142698 : Forces 13 101 11 [1,9,0,4,0,6,8,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step220787
  decide +kernel

theorem step81898 : Forces 13 101 10 [1,9,0,4,0,6,8,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step142698
  decide +kernel

theorem step81899 : Forces 13 101 10 [1,0,9,4,0,6,8,3,0,0,5,2] [] Required := by
  refine priced 3334 [(98,p 0x1964c4a0624e292622414820a3162882),(98,p 0x1964c4a0624e25262241481ca3162882),(229,p 0x653252812938d14a4122082),(196,p 0x294a0a1082)] ?_
  decide +kernel

theorem step81900 : Forces 13 101 10 [1,0,0,4,9,6,8,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step81901 : Forces 13 101 10 [1,0,0,4,0,6,8,3,9,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0x19314918a40c51c628c4c929089e3882),(417,p 0x19314918a40c51c528c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step81902 : Forces 13 101 10 [1,0,0,4,0,6,8,3,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step39194 : Forces 13 101 9 [1,0,0,4,0,6,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81898⟩, step81899⟩, True.intro⟩, step81900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81901⟩, step81902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39195 : Forces 13 101 9 [1,0,0,4,0,6,0,3,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step81903 : Forces 13 101 10 [1,0,0,4,0,6,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step220788 : Forces 13 101 12 [1,9,0,4,0,6,0,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220789 : Forces 13 101 12 [1,9,11,4,0,6,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220790 : Forces 13 101 12 [1,9,0,4,11,6,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step314076 : Forces 13 101 13 [1,9,0,4,0,6,11,3,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314077 : Forces 13 101 13 [1,9,12,4,0,6,11,3,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525281a2948)] ?_
  decide +kernel

theorem step314078 : Forces 13 101 13 [1,9,0,4,12,6,11,3,0,8,5,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step314079 : Forces 13 101 13 [1,9,0,4,0,6,11,3,12,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220791 : Forces 13 101 12 [1,9,0,4,0,6,11,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step314076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314077⟩, True.intro⟩, step314078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220792 : Forces 13 101 12 [1,9,0,4,0,6,0,3,11,8,5,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step142699 : Forces 13 101 11 [1,9,0,4,0,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step220788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220789⟩, True.intro⟩, step220790⟩, True.intro⟩, step220791⟩, True.intro⟩, step220792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81904 : Forces 13 101 10 [1,9,0,4,0,6,0,3,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step142699
  decide +kernel

theorem step81905 : Forces 13 101 10 [1,0,9,4,0,6,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step81906 : Forces 13 101 10 [1,0,0,4,9,6,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step81907 : Forces 13 101 10 [1,0,0,4,0,6,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step81908 : Forces 13 101 10 [1,0,0,4,0,6,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39196 : Forces 13 101 9 [1,0,0,4,0,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step81903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81904⟩, step81905⟩, True.intro⟩, step81906⟩, True.intro⟩, step81907⟩, True.intro⟩, step81908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17618 : Forces 13 101 8 [1,0,0,4,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39191⟩, step39192⟩, True.intro⟩, step39193⟩, True.intro⟩, step39194⟩, True.intro⟩, step39195⟩, step39196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8166 : Forces 13 101 7 [1,0,0,4,0,6,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17618
  decide +kernel

theorem step39197 : Forces 13 101 9 [1,0,0,4,0,0,6,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step39198 : Forces 13 101 9 [1,8,0,4,0,0,6,3,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39199 : Forces 13 101 9 [1,0,8,4,0,0,6,3,0,0,5,2] [] Required := by
  refine priced 10000 [(488,p 0x32c98940c49c9a241481ca3162882),(853,p 0x32a92940949c89a294814a3122082),(244,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step39200 : Forces 13 101 9 [1,0,0,4,8,0,6,3,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step142700 : Forces 13 101 11 [1,0,0,4,0,8,6,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step314080 : Forces 13 101 13 [1,10,0,4,0,8,6,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step384602 : Forces 13 101 14 [1,10,12,4,0,8,6,3,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step384603 : Forces 13 101 14 [1,10,12,4,13,8,6,3,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step384604 : Forces 13 101 14 [1,10,12,4,0,8,6,3,13,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step440276 : Forces 13 101 16 [1,10,12,4,0,8,6,3,0,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step440277 : Forces 13 101 16 [1,10,12,4,15,8,6,3,0,13,5,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step440278 : Forces 13 101 16 [1,10,12,4,0,8,6,3,15,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step422351 : Forces 13 101 15 [1,10,12,4,0,8,6,3,0,13,5,2] [] Required := by
  refine splitGap ?_ step440276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384605 : Forces 13 101 14 [1,10,12,4,0,8,6,3,0,13,5,2] [] Required := by
  refine advance 5 7 ?_ step422351
  decide +kernel

theorem step314081 : Forces 13 101 13 [1,10,12,4,0,8,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step384602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384604⟩, step384605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314082 : Forces 13 101 13 [1,10,0,4,12,8,6,3,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step314083 : Forces 13 101 13 [1,10,0,4,0,8,6,3,12,0,5,2] [] Required := by
  refine priced 10004 [(270,p 0xc98a48c520628e29462641483c518828c2),(271,p 0x64c524629031472641483c518828c2),(270,p 0x64c524629031472241482c418820c2)] ?_
  decide +kernel

theorem step314084 : Forces 13 101 13 [1,10,0,4,0,8,6,3,0,12,5,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step220793 : Forces 13 101 12 [1,10,0,4,0,8,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314081⟩, True.intro⟩, step314082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314083⟩, step314084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142701 : Forces 13 101 11 [1,10,0,4,0,8,6,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step220793
  decide +kernel

theorem step142702 : Forces 13 101 11 [1,0,10,4,0,8,6,3,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step142703 : Forces 13 101 11 [1,0,0,4,10,8,6,3,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step142704 : Forces 13 101 11 [1,0,0,4,0,8,6,3,10,0,5,2] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step142705 : Forces 13 101 11 [1,0,0,4,0,8,6,3,0,10,5,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step81909 : Forces 13 101 10 [1,0,0,4,0,8,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142701⟩, step142702⟩, True.intro⟩, step142703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142704⟩, step142705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39201 : Forces 13 101 9 [1,0,0,4,0,8,6,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step81909
  decide +kernel

theorem step39202 : Forces 13 101 9 [1,0,0,4,0,0,6,3,8,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step39203 : Forces 13 101 9 [1,0,0,4,0,0,6,3,0,8,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x3c529448a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step17619 : Forces 13 101 8 [1,0,0,4,0,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39198⟩, step39199⟩, True.intro⟩, step39200⟩, step39201⟩, True.intro⟩, True.intro⟩, step39202⟩, step39203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8167 : Forces 13 101 7 [1,0,0,4,0,0,6,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17619
  decide +kernel

theorem step8168 : Forces 13 101 7 [1,0,0,4,0,0,0,3,6,0,5,2] [] Required := by
  refine priced 9997 [(816,p 0x64c52462905534472906962882),(204,p 0x64c52462904d33462905922082),(102,p 0x44631838a1082),(307,p 0x3c631838a1082),(102,p 0xf18c60a1082),(102,p 0x18c60a1082),(408,p 0xa1082)] ?_
  decide +kernel

theorem step39204 : Forces 13 101 9 [1,0,0,4,0,0,0,3,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step142706 : Forces 13 101 11 [1,8,0,4,0,0,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step142707 : Forces 13 101 11 [1,8,10,4,0,0,0,3,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x3262505513462902946),(1111,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step314085 : Forces 13 101 13 [1,8,0,4,10,0,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step314086 : Forces 13 101 13 [1,8,12,4,10,0,0,3,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xc9894114463143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step440279 : Forces 13 101 16 [1,8,0,4,10,12,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440280 : Forces 13 101 16 [1,8,15,4,10,12,0,3,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839439c8)] ?_
  decide +kernel

theorem step447694 : Forces 13 101 17 [1,8,0,4,10,12,15,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447695 : Forces 13 101 17 [1,8,16,4,10,12,15,3,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step447696 : Forces 13 101 17 [1,8,0,4,10,12,15,3,16,6,5,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step440281 : Forces 13 101 16 [1,8,0,4,10,12,15,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440282 : Forces 13 101 16 [1,8,0,4,10,12,0,3,15,6,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step422352 : Forces 13 101 15 [1,8,0,4,10,12,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440281⟩, True.intro⟩, step440282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384606 : Forces 13 101 14 [1,8,0,4,10,12,0,3,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step422352
  decide +kernel

theorem step314087 : Forces 13 101 13 [1,8,0,4,10,12,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384606
  decide +kernel

theorem step314088 : Forces 13 101 13 [1,8,0,4,10,0,12,3,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step314089 : Forces 13 101 13 [1,8,0,4,10,0,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step220794 : Forces 13 101 12 [1,8,0,4,10,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314086⟩, True.intro⟩, True.intro⟩, step314087⟩, step314088⟩, True.intro⟩, step314089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142708 : Forces 13 101 11 [1,8,0,4,10,0,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step220794
  decide +kernel

theorem step314090 : Forces 13 101 13 [1,8,0,4,0,10,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314091 : Forces 13 101 13 [1,8,12,4,0,10,0,3,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] ?_
  decide +kernel

theorem step422353 : Forces 13 101 15 [1,8,0,4,12,10,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422354 : Forces 13 101 15 [1,8,14,4,12,10,0,3,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 22 ?_
  decide +kernel

theorem step440283 : Forces 13 101 16 [1,8,0,4,12,10,14,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440284 : Forces 13 101 16 [1,8,15,4,12,10,14,3,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step440285 : Forces 13 101 16 [1,8,0,4,12,10,14,3,15,6,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step422355 : Forces 13 101 15 [1,8,0,4,12,10,14,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422356 : Forces 13 101 15 [1,8,0,4,12,10,0,3,14,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x44839839ca24418820c2),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step384607 : Forces 13 101 14 [1,8,0,4,12,10,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422355⟩, True.intro⟩, step422356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314092 : Forces 13 101 13 [1,8,0,4,12,10,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384607
  decide +kernel

theorem step422357 : Forces 13 101 15 [1,8,0,4,0,10,12,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422358 : Forces 13 101 15 [1,8,14,4,0,10,12,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step447697 : Forces 13 101 17 [1,8,0,4,14,10,12,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447698 : Forces 13 101 17 [1,8,16,4,14,10,12,3,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step447699 : Forces 13 101 17 [1,8,0,4,14,10,12,3,16,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step440286 : Forces 13 101 16 [1,8,0,4,14,10,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422359 : Forces 13 101 15 [1,8,0,4,14,10,12,3,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step440286
  decide +kernel

theorem step422360 : Forces 13 101 15 [1,8,0,4,0,10,12,3,14,6,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step384608 : Forces 13 101 14 [1,8,0,4,0,10,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422358⟩, True.intro⟩, step422359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314093 : Forces 13 101 13 [1,8,0,4,0,10,12,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384608
  decide +kernel

theorem step314094 : Forces 13 101 13 [1,8,0,4,0,10,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220795 : Forces 13 101 12 [1,8,0,4,0,10,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314091⟩, True.intro⟩, step314092⟩, True.intro⟩, step314093⟩, True.intro⟩, step314094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142709 : Forces 13 101 11 [1,8,0,4,0,10,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step220795
  decide +kernel

theorem step142710 : Forces 13 101 11 [1,8,0,4,0,0,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142711 : Forces 13 101 11 [1,8,0,4,0,0,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81910 : Forces 13 101 10 [1,8,0,4,0,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142707⟩, True.intro⟩, step142708⟩, step142709⟩, step142710⟩, True.intro⟩, step142711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39205 : Forces 13 101 9 [1,8,0,4,0,0,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step81910
  decide +kernel

theorem step39206 : Forces 13 101 9 [1,0,8,4,0,0,0,3,0,6,5,2] [] Required := by
  refine priced 100 [(2,p 0x1931282a9a2414818a3162882),(7,p 0x1931282689e314818a3122082),(3,p 0x1729282289a314814a3122082),(12,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step39207 : Forces 13 101 9 [1,0,0,4,8,0,0,3,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step81911 : Forces 13 101 10 [1,0,0,4,0,8,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step314095 : Forces 13 101 13 [1,9,0,4,0,8,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422361 : Forces 13 101 15 [1,9,12,4,0,8,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422362 : Forces 13 101 15 [1,9,12,4,14,8,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step422363 : Forces 13 101 15 [1,9,12,4,0,8,14,3,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step422364 : Forces 13 101 15 [1,9,12,4,0,8,0,3,14,6,5,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step384609 : Forces 13 101 14 [1,9,12,4,0,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422362⟩, True.intro⟩, step422363⟩, True.intro⟩, step422364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314096 : Forces 13 101 13 [1,9,12,4,0,8,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384609
  decide +kernel

theorem step422365 : Forces 13 101 15 [1,9,0,4,12,8,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422366 : Forces 13 101 15 [1,9,14,4,12,8,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step440287 : Forces 13 101 16 [1,9,0,4,12,8,14,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440288 : Forces 13 101 16 [1,9,15,4,12,8,14,3,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step440289 : Forces 13 101 16 [1,9,0,4,12,8,14,3,15,6,5,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step422367 : Forces 13 101 15 [1,9,0,4,12,8,14,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422368 : Forces 13 101 15 [1,9,0,4,12,8,0,3,14,6,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step384610 : Forces 13 101 14 [1,9,0,4,12,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422367⟩, True.intro⟩, step422368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314097 : Forces 13 101 13 [1,9,0,4,12,8,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384610
  decide +kernel

theorem step422369 : Forces 13 101 15 [1,9,0,4,0,8,12,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422370 : Forces 13 101 15 [1,9,14,4,0,8,12,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447700 : Forces 13 101 17 [1,9,0,4,14,8,12,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447701 : Forces 13 101 17 [1,9,16,4,14,8,12,3,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step447702 : Forces 13 101 17 [1,9,0,4,14,8,12,3,16,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step440290 : Forces 13 101 16 [1,9,0,4,14,8,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422371 : Forces 13 101 15 [1,9,0,4,14,8,12,3,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step440290
  decide +kernel

theorem step422372 : Forces 13 101 15 [1,9,0,4,0,8,12,3,14,6,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step384611 : Forces 13 101 14 [1,9,0,4,0,8,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422370⟩, True.intro⟩, step422371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314098 : Forces 13 101 13 [1,9,0,4,0,8,12,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384611
  decide +kernel

theorem step314099 : Forces 13 101 13 [1,9,0,4,0,8,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220796 : Forces 13 101 12 [1,9,0,4,0,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314096⟩, True.intro⟩, step314097⟩, True.intro⟩, step314098⟩, True.intro⟩, step314099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142712 : Forces 13 101 11 [1,9,0,4,0,8,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step220796
  decide +kernel

theorem step81912 : Forces 13 101 10 [1,9,0,4,0,8,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step142712
  decide +kernel

theorem step81913 : Forces 13 101 10 [1,0,9,4,0,8,0,3,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step81914 : Forces 13 101 10 [1,0,0,4,9,8,0,3,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step81915 : Forces 13 101 10 [1,0,0,4,0,8,9,3,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c4482906962882),(1333,p 0x12948529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step81916 : Forces 13 101 10 [1,0,0,4,0,8,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39208 : Forces 13 101 9 [1,0,0,4,0,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step81911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81912⟩, step81913⟩, True.intro⟩, step81914⟩, True.intro⟩, step81915⟩, True.intro⟩, step81916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39209 : Forces 13 101 9 [1,0,0,4,0,0,8,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39210 : Forces 13 101 9 [1,0,0,4,0,0,0,3,8,6,5,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17620 : Forces 13 101 8 [1,0,0,4,0,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step39204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39205⟩, step39206⟩, True.intro⟩, step39207⟩, step39208⟩, step39209⟩, True.intro⟩, step39210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8169 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17620
  decide +kernel

theorem step3143 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step8162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8163⟩, step8164⟩, True.intro⟩, step8165⟩, step8166⟩, step8167⟩, True.intro⟩, step8168⟩, step8169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3144 : Forces 13 101 6 [1,0,0,0,4,0,0,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step17621 : Forces 13 101 8 [1,5,0,0,4,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
