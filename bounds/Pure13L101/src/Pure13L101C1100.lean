import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7230 : Forces 13 101 7 [1,0,0,3,0,0,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step7231 : Forces 13 101 7 [1,6,0,3,0,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7232 : Forces 13 101 7 [1,0,6,3,0,0,0,4,0,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x65931282a9a241481ca3162882),(948,p 0x65729282689a314814a3122082),(259,p 0x32992941144d14a4122082),(86,p 0x294a1e318c)] ?_
  decide +kernel

theorem step7233 : Forces 13 101 7 [1,0,0,3,6,0,0,4,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step35143 : Forces 13 101 9 [1,0,0,3,0,6,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step134768 : Forces 13 101 11 [1,8,0,3,0,6,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211089 : Forces 13 101 12 [1,8,10,3,0,6,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step211090 : Forces 13 101 12 [1,8,10,3,11,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step211091 : Forces 13 101 12 [1,8,10,3,0,6,11,4,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step303654 : Forces 13 101 13 [1,8,10,3,0,6,0,4,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303655 : Forces 13 101 13 [1,8,10,3,12,6,0,4,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303656 : Forces 13 101 13 [1,8,10,3,0,6,12,4,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step303657 : Forces 13 101 13 [1,8,10,3,0,6,0,4,11,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step211092 : Forces 13 101 12 [1,8,10,3,0,6,0,4,11,0,5,2] [] Required := by
  refine splitGap ?_ step303654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303655⟩, True.intro⟩, step303656⟩, True.intro⟩, True.intro⟩, step303657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211093 : Forces 13 101 12 [1,8,10,3,0,6,0,4,0,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step134769 : Forces 13 101 11 [1,8,10,3,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step211089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211090⟩, True.intro⟩, step211091⟩, True.intro⟩, step211092⟩, step211093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134770 : Forces 13 101 11 [1,8,0,3,10,6,0,4,0,0,5,2] [] Required := by
  refine priced 9999 [(727,p 0x1964c4a0a92730839441c834618830c2),(182,p 0x1964c4a0a92730839441c82c418820c2)] ?_
  decide +kernel

theorem step211094 : Forces 13 101 12 [1,8,0,3,0,6,10,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211095 : Forces 13 101 12 [1,8,11,3,0,6,10,4,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step211096 : Forces 13 101 12 [1,8,0,3,11,6,10,4,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step303658 : Forces 13 101 13 [1,8,0,3,0,6,10,4,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303659 : Forces 13 101 13 [1,8,12,3,0,6,10,4,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303660 : Forces 13 101 13 [1,8,0,3,12,6,10,4,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303661 : Forces 13 101 13 [1,8,0,3,0,6,10,4,11,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211097 : Forces 13 101 12 [1,8,0,3,0,6,10,4,11,0,5,2] [] Required := by
  refine splitGap ?_ step303658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303659⟩, True.intro⟩, step303660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211098 : Forces 13 101 12 [1,8,0,3,0,6,10,4,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step134771 : Forces 13 101 11 [1,8,0,3,0,6,10,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step211094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211095⟩, True.intro⟩, step211096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211097⟩, step211098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211099 : Forces 13 101 12 [1,8,0,3,0,6,0,4,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211100 : Forces 13 101 12 [1,8,11,3,0,6,0,4,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211101 : Forces 13 101 12 [1,8,0,3,11,6,0,4,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step303662 : Forces 13 101 13 [1,8,0,3,0,6,11,4,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303663 : Forces 13 101 13 [1,8,12,3,0,6,11,4,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303664 : Forces 13 101 13 [1,8,0,3,12,6,11,4,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303665 : Forces 13 101 13 [1,8,0,3,0,6,11,4,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step211102 : Forces 13 101 12 [1,8,0,3,0,6,11,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step303662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303663⟩, True.intro⟩, step303664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211103 : Forces 13 101 12 [1,8,0,3,0,6,0,4,10,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134772 : Forces 13 101 11 [1,8,0,3,0,6,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step211099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211100⟩, True.intro⟩, step211101⟩, True.intro⟩, step211102⟩, True.intro⟩, True.intro⟩, step211103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211104 : Forces 13 101 12 [1,8,0,3,0,6,0,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211105 : Forces 13 101 12 [1,8,11,3,0,6,0,4,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step211106 : Forces 13 101 12 [1,8,0,3,11,6,0,4,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step211107 : Forces 13 101 12 [1,8,0,3,0,6,11,4,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step211108 : Forces 13 101 12 [1,8,0,3,0,6,0,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134773 : Forces 13 101 11 [1,8,0,3,0,6,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step211104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211105⟩, True.intro⟩, step211106⟩, True.intro⟩, step211107⟩, True.intro⟩, step211108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74927 : Forces 13 101 10 [1,8,0,3,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step134768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134769⟩, True.intro⟩, step134770⟩, True.intro⟩, step134771⟩, True.intro⟩, step134772⟩, step134773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35144 : Forces 13 101 9 [1,8,0,3,0,6,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74927
  decide +kernel

theorem step74928 : Forces 13 101 10 [1,0,8,3,0,6,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step74929 : Forces 13 101 10 [1,9,8,3,0,6,0,4,0,0,5,2] [] Required := by
  refine priced 73 [(1,p 0xcb262504c939868c520628c2944),(1,p 0x65931282649cc3462902946),(1,p 0x65931282641cc3462902946),(10,p 0x65525282641cc3462902946),(2,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74930 : Forces 13 101 10 [1,0,8,3,9,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step74931 : Forces 13 101 10 [1,0,8,3,0,6,9,4,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1964c4a0624e2d2622414820a31a3082),(1,p 0x1964c4a0524e252622414818a3122082),(2,p 0x655252812938d18a4122082),(2,p 0x32a92940d14a4122082)] ?_
  decide +kernel

theorem step74932 : Forces 13 101 10 [1,0,8,3,0,6,0,4,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step134774 : Forces 13 101 11 [1,0,8,3,0,6,0,4,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step134775 : Forces 13 101 11 [1,10,8,3,0,6,0,4,0,9,5,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step134776 : Forces 13 101 11 [1,0,8,3,10,6,0,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step134777 : Forces 13 101 11 [1,0,8,3,0,6,10,4,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step134778 : Forces 13 101 11 [1,0,8,3,0,6,0,4,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step74933 : Forces 13 101 10 [1,0,8,3,0,6,0,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step134774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134775⟩, True.intro⟩, True.intro⟩, step134776⟩, True.intro⟩, step134777⟩, True.intro⟩, step134778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35145 : Forces 13 101 9 [1,0,8,3,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step74928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74929⟩, True.intro⟩, True.intro⟩, step74930⟩, True.intro⟩, step74931⟩, True.intro⟩, step74932⟩, step74933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35146 : Forces 13 101 9 [1,0,0,3,8,6,0,4,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step74934 : Forces 13 101 10 [1,0,0,3,0,6,8,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211109 : Forces 13 101 12 [1,9,0,3,0,6,8,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211110 : Forces 13 101 12 [1,9,11,3,0,6,8,4,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step211111 : Forces 13 101 12 [1,9,0,3,11,6,8,4,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step211112 : Forces 13 101 12 [1,9,0,3,0,6,8,4,11,0,5,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a48c520628e31462649483c618830c2),(267,p 0x32629229481a314824418820c2),(533,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step211113 : Forces 13 101 12 [1,9,0,3,0,6,8,4,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step134779 : Forces 13 101 11 [1,9,0,3,0,6,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step211109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211110⟩, True.intro⟩, step211111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211112⟩, step211113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74935 : Forces 13 101 10 [1,9,0,3,0,6,8,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step134779
  decide +kernel

theorem step74936 : Forces 13 101 10 [1,0,9,3,0,6,8,4,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74937 : Forces 13 101 10 [1,0,0,3,9,6,8,4,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step74938 : Forces 13 101 10 [1,0,0,3,0,6,8,4,9,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74939 : Forces 13 101 10 [1,0,0,3,0,6,8,4,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step35147 : Forces 13 101 9 [1,0,0,3,0,6,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step74934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74935⟩, step74936⟩, True.intro⟩, step74937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74938⟩, step74939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35148 : Forces 13 101 9 [1,0,0,3,0,6,0,4,8,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x32629231482a49cc4482906962882),(1,p 0x32629229482649cc3462905922082)] ?_
  decide +kernel

theorem step74940 : Forces 13 101 10 [1,0,0,3,0,6,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step211114 : Forces 13 101 12 [1,9,0,3,0,6,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211115 : Forces 13 101 12 [1,9,11,3,0,6,0,4,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step211116 : Forces 13 101 12 [1,9,0,3,11,6,0,4,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x64c4a0a92730839441c834618830c2),(2,p 0x64c4a0a92730839441c834518828c2),(1,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step211117 : Forces 13 101 12 [1,9,0,3,0,6,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step211118 : Forces 13 101 12 [1,9,0,3,0,6,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step134780 : Forces 13 101 11 [1,9,0,3,0,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step211114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211115⟩, True.intro⟩, step211116⟩, True.intro⟩, step211117⟩, True.intro⟩, step211118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74941 : Forces 13 101 10 [1,9,0,3,0,6,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step134780
  decide +kernel

theorem step134781 : Forces 13 101 11 [1,0,9,3,0,6,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step134782 : Forces 13 101 11 [1,10,9,3,0,6,0,4,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step134783 : Forces 13 101 11 [1,0,9,3,10,6,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step134784 : Forces 13 101 11 [1,0,9,3,0,6,10,4,0,8,5,2] [] Required := by
  refine priced 10000 [(385,p 0x64c4a0624e2d2622414820a31a3082),(384,p 0x64c4a0524e252622414818a3122082),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step134785 : Forces 13 101 11 [1,0,9,3,0,6,0,4,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step74942 : Forces 13 101 10 [1,0,9,3,0,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step134781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134782⟩, True.intro⟩, True.intro⟩, step134783⟩, True.intro⟩, step134784⟩, True.intro⟩, step134785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74943 : Forces 13 101 10 [1,0,0,3,9,6,0,4,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step74944 : Forces 13 101 10 [1,0,0,3,0,6,9,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step74945 : Forces 13 101 10 [1,0,0,3,0,6,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step35149 : Forces 13 101 9 [1,0,0,3,0,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step74940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74941⟩, step74942⟩, True.intro⟩, step74943⟩, True.intro⟩, step74944⟩, True.intro⟩, step74945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15710 : Forces 13 101 8 [1,0,0,3,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step35143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35144⟩, step35145⟩, True.intro⟩, step35146⟩, True.intro⟩, step35147⟩, True.intro⟩, step35148⟩, step35149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7234 : Forces 13 101 7 [1,0,0,3,0,6,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15710
  decide +kernel

theorem step35150 : Forces 13 101 9 [1,0,0,3,0,0,6,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step211119 : Forces 13 101 12 [1,8,0,3,0,0,6,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211120 : Forces 13 101 12 [1,8,11,3,0,0,6,4,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281293912c52902946)] ?_
  decide +kernel

theorem step303666 : Forces 13 101 13 [1,8,0,3,11,0,6,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377187 : Forces 13 101 14 [1,8,12,3,11,0,6,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step377188 : Forces 13 101 14 [1,8,12,3,11,13,6,4,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step377189 : Forces 13 101 14 [1,8,12,3,11,0,6,4,13,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step377190 : Forces 13 101 14 [1,8,12,3,11,0,6,4,0,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step303667 : Forces 13 101 13 [1,8,12,3,11,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step377187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377188⟩, True.intro⟩, True.intro⟩, step377189⟩, step377190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303668 : Forces 13 101 13 [1,8,0,3,11,12,6,4,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x32c98940a49c4a4c34518828c2),(270,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step303669 : Forces 13 101 13 [1,8,0,3,11,0,6,4,12,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314418834518828c2),(454,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step377191 : Forces 13 101 14 [1,8,0,3,11,0,6,4,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step438530 : Forces 13 101 16 [1,8,13,3,11,0,6,4,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step438531 : Forces 13 101 16 [1,8,13,3,11,15,6,4,0,12,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step438532 : Forces 13 101 16 [1,8,13,3,11,0,6,4,15,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step418289 : Forces 13 101 15 [1,8,13,3,11,0,6,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step438530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438531⟩, True.intro⟩, True.intro⟩, step438532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377192 : Forces 13 101 14 [1,8,13,3,11,0,6,4,0,12,5,2] [] Required := by
  refine advance 3 5 ?_ step418289
  decide +kernel

theorem step377193 : Forces 13 101 14 [1,8,0,3,11,13,6,4,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377194 : Forces 13 101 14 [1,8,0,3,11,0,6,4,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step303670 : Forces 13 101 13 [1,8,0,3,11,0,6,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step377191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377192⟩, True.intro⟩, True.intro⟩, step377193⟩, True.intro⟩, True.intro⟩, step377194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211121 : Forces 13 101 12 [1,8,0,3,11,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step303666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303667⟩, True.intro⟩, True.intro⟩, step303668⟩, True.intro⟩, True.intro⟩, step303669⟩, step303670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303671 : Forces 13 101 13 [1,8,0,3,0,11,6,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303672 : Forces 13 101 13 [1,8,12,3,0,11,6,4,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step303673 : Forces 13 101 13 [1,8,0,3,12,11,6,4,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x32c98940a49c4a4c34518828c2),(270,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step377195 : Forces 13 101 14 [1,8,0,3,0,11,6,4,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377196 : Forces 13 101 14 [1,8,13,3,0,11,6,4,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step377197 : Forces 13 101 14 [1,8,0,3,13,11,6,4,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step377198 : Forces 13 101 14 [1,8,0,3,0,11,6,4,12,13,5,2] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step303674 : Forces 13 101 13 [1,8,0,3,0,11,6,4,12,0,5,2] [] Required := by
  refine splitGap ?_ step377195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377196⟩, True.intro⟩, step377197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303675 : Forces 13 101 13 [1,8,0,3,0,11,6,4,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step211122 : Forces 13 101 12 [1,8,0,3,0,11,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step303671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303672⟩, True.intro⟩, step303673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303674⟩, step303675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211123 : Forces 13 101 12 [1,8,0,3,0,0,6,4,11,0,5,2] [] Required := by
  refine priced 10005 [(63,p 0x19314918a40c51caa6494844618830c2),(687,p 0x19314918a40c51c9a2414834518828c2),(313,p 0xc528896294824418820c2),(375,p 0x631818c6)] ?_
  decide +kernel

theorem step303676 : Forces 13 101 13 [1,8,0,3,0,0,6,4,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303677 : Forces 13 101 13 [1,8,12,3,0,0,6,4,0,11,5,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step377199 : Forces 13 101 14 [1,8,0,3,12,0,6,4,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377200 : Forces 13 101 14 [1,8,13,3,12,0,6,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step418290 : Forces 13 101 15 [1,8,0,3,12,13,6,4,0,11,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418291 : Forces 13 101 15 [1,8,14,3,12,13,6,4,0,11,5,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step418292 : Forces 13 101 15 [1,8,0,3,12,13,6,4,14,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step377201 : Forces 13 101 14 [1,8,0,3,12,13,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step418290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377202 : Forces 13 101 14 [1,8,0,3,12,0,6,4,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step303678 : Forces 13 101 13 [1,8,0,3,12,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step377199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377200⟩, True.intro⟩, True.intro⟩, step377201⟩, True.intro⟩, True.intro⟩, step377202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303679 : Forces 13 101 13 [1,8,0,3,0,12,6,4,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step303680 : Forces 13 101 13 [1,8,0,3,0,0,6,4,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211124 : Forces 13 101 12 [1,8,0,3,0,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step303676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303677⟩, True.intro⟩, step303678⟩, step303679⟩, True.intro⟩, True.intro⟩, step303680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134786 : Forces 13 101 11 [1,8,0,3,0,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step211119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211120⟩, True.intro⟩, step211121⟩, step211122⟩, True.intro⟩, True.intro⟩, step211123⟩, step211124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74946 : Forces 13 101 10 [1,8,0,3,0,0,6,4,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step134786
  decide +kernel

theorem step35151 : Forces 13 101 9 [1,8,0,3,0,0,6,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74946
  decide +kernel

theorem step35152 : Forces 13 101 9 [1,0,8,3,0,0,6,4,0,0,5,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c9a241481ca3162882),(1087,p 0x32a92940949c89a294814a3122082),(435,p 0xa528318c)] ?_
  decide +kernel

theorem step35153 : Forces 13 101 9 [1,0,0,3,8,0,6,4,0,0,5,2] [] Required := by
  refine priced 10004 [(619,p 0x32c98940c49c99062883106962882),(103,p 0x32c94940949c89062883106962882),(309,p 0x32a92940949c88e62873105962882),(618,p 0x294a0a1082)] ?_
  decide +kernel

theorem step74947 : Forces 13 101 10 [1,0,0,3,0,8,6,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step74948 : Forces 13 101 10 [1,9,0,3,0,8,6,4,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step74949 : Forces 13 101 10 [1,0,9,3,0,8,6,4,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1964c4a0624e2d2622414820a31a3082),(1,p 0x1964c4a0524e252622414818a3122082),(2,p 0x655252812938d18a4122082),(2,p 0x32a92940d14a4122082)] ?_
  decide +kernel

theorem step74950 : Forces 13 101 10 [1,0,0,3,9,8,6,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step74951 : Forces 13 101 10 [1,0,0,3,0,8,6,4,9,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74952 : Forces 13 101 10 [1,0,0,3,0,8,6,4,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step35154 : Forces 13 101 9 [1,0,0,3,0,8,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step74947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74948⟩, step74949⟩, True.intro⟩, step74950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74951⟩, step74952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35155 : Forces 13 101 9 [1,0,0,3,0,0,6,4,8,0,5,2] [] Required := by
  refine priced 5002 [(249,p 0x326292314818a3934c82907962882),(149,p 0x326292314818a3933c72905962882),(25,p 0x3262922d4814a3933c72905922082),(373,p 0x631848a1082)] ?_
  decide +kernel

theorem step35156 : Forces 13 101 9 [1,0,0,3,0,0,6,4,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(769,p 0x34529448a1082),(770,p 0x631838a1082),(384,p 0xa1082)] ?_
  decide +kernel

theorem step15711 : Forces 13 101 8 [1,0,0,3,0,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step35150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35151⟩, step35152⟩, True.intro⟩, step35153⟩, step35154⟩, True.intro⟩, True.intro⟩, step35155⟩, step35156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7235 : Forces 13 101 7 [1,0,0,3,0,0,6,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15711
  decide +kernel

theorem step7236 : Forces 13 101 7 [1,0,0,3,0,0,0,4,6,0,5,2] [] Required := by
  refine priced 9997 [(816,p 0x64c52462905534472906962882),(204,p 0x64c52462904d33462905922082),(102,p 0x44631838a1082),(307,p 0x3c631838a1082),(102,p 0xf18c60a1082),(102,p 0x18c60a1082),(408,p 0xa1082)] ?_
  decide +kernel

theorem step35157 : Forces 13 101 9 [1,0,0,3,0,0,0,4,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step134787 : Forces 13 101 11 [1,8,0,3,0,0,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134788 : Forces 13 101 11 [1,8,10,3,0,0,0,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134789 : Forces 13 101 11 [1,8,0,3,10,0,0,4,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303681 : Forces 13 101 13 [1,8,0,3,0,10,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303682 : Forces 13 101 13 [1,8,12,3,0,10,0,4,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418293 : Forces 13 101 15 [1,8,0,3,12,10,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418294 : Forces 13 101 15 [1,8,14,3,12,10,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 22 ?_
  decide +kernel

theorem step446644 : Forces 13 101 17 [1,8,0,3,12,10,14,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446645 : Forces 13 101 17 [1,8,16,3,12,10,14,4,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step446646 : Forces 13 101 17 [1,8,0,3,12,10,14,4,16,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step438533 : Forces 13 101 16 [1,8,0,3,12,10,14,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step446644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418295 : Forces 13 101 15 [1,8,0,3,12,10,14,4,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step438533
  decide +kernel

theorem step418296 : Forces 13 101 15 [1,8,0,3,12,10,0,4,14,6,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step377203 : Forces 13 101 14 [1,8,0,3,12,10,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step418293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418295⟩, True.intro⟩, step418296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303683 : Forces 13 101 13 [1,8,0,3,12,10,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377203
  decide +kernel

theorem step418297 : Forces 13 101 15 [1,8,0,3,0,10,12,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418298 : Forces 13 101 15 [1,8,14,3,0,10,12,4,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step438534 : Forces 13 101 16 [1,8,0,3,14,10,12,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438535 : Forces 13 101 16 [1,8,15,3,14,10,12,4,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step438536 : Forces 13 101 16 [1,8,0,3,14,10,12,4,15,6,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step418299 : Forces 13 101 15 [1,8,0,3,14,10,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step438534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418300 : Forces 13 101 15 [1,8,0,3,0,10,12,4,14,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step377204 : Forces 13 101 14 [1,8,0,3,0,10,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step418297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418298⟩, True.intro⟩, step418299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303684 : Forces 13 101 13 [1,8,0,3,0,10,12,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377204
  decide +kernel

theorem step303685 : Forces 13 101 13 [1,8,0,3,0,10,0,4,12,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step211125 : Forces 13 101 12 [1,8,0,3,0,10,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step303681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303682⟩, True.intro⟩, step303683⟩, True.intro⟩, step303684⟩, True.intro⟩, step303685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134790 : Forces 13 101 11 [1,8,0,3,0,10,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step211125
  decide +kernel

theorem step303686 : Forces 13 101 13 [1,8,0,3,0,0,10,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303687 : Forces 13 101 13 [1,8,12,3,0,0,10,4,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step303688 : Forces 13 101 13 [1,8,0,3,12,0,10,4,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step438537 : Forces 13 101 16 [1,8,0,3,0,12,10,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step438538 : Forces 13 101 16 [1,8,15,3,0,12,10,4,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step446647 : Forces 13 101 17 [1,8,0,3,15,12,10,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446648 : Forces 13 101 17 [1,8,16,3,15,12,10,4,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step446649 : Forces 13 101 17 [1,8,0,3,15,12,10,4,16,6,5,2] [] Required := by
  refine collision 4 6 8 11 27 ?_
  decide +kernel

theorem step438539 : Forces 13 101 16 [1,8,0,3,15,12,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step446647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438540 : Forces 13 101 16 [1,8,0,3,0,12,10,4,15,6,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step418301 : Forces 13 101 15 [1,8,0,3,0,12,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step438537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438538⟩, True.intro⟩, step438539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377205 : Forces 13 101 14 [1,8,0,3,0,12,10,4,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step418301
  decide +kernel

theorem step303689 : Forces 13 101 13 [1,8,0,3,0,12,10,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377205
  decide +kernel

theorem step303690 : Forces 13 101 13 [1,8,0,3,0,0,10,4,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step211126 : Forces 13 101 12 [1,8,0,3,0,0,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step303686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303687⟩, True.intro⟩, step303688⟩, step303689⟩, True.intro⟩, True.intro⟩, step303690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134791 : Forces 13 101 11 [1,8,0,3,0,0,10,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step211126
  decide +kernel

theorem step134792 : Forces 13 101 11 [1,8,0,3,0,0,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step74953 : Forces 13 101 10 [1,8,0,3,0,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step134787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134788⟩, True.intro⟩, step134789⟩, step134790⟩, step134791⟩, True.intro⟩, step134792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35158 : Forces 13 101 9 [1,8,0,3,0,0,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step74953
  decide +kernel

theorem step35159 : Forces 13 101 9 [1,0,8,3,0,0,0,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35160 : Forces 13 101 9 [1,0,0,3,8,0,0,4,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step74954 : Forces 13 101 10 [1,0,0,3,0,8,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step303691 : Forces 13 101 13 [1,9,0,3,0,8,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303692 : Forces 13 101 13 [1,9,12,3,0,8,0,4,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418302 : Forces 13 101 15 [1,9,0,3,12,8,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418303 : Forces 13 101 15 [1,9,14,3,12,8,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step446650 : Forces 13 101 17 [1,9,0,3,12,8,14,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446651 : Forces 13 101 17 [1,9,16,3,12,8,14,4,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 26 ?_
  decide +kernel

theorem step446652 : Forces 13 101 17 [1,9,0,3,12,8,14,4,16,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step438541 : Forces 13 101 16 [1,9,0,3,12,8,14,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step446650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418304 : Forces 13 101 15 [1,9,0,3,12,8,14,4,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step438541
  decide +kernel

theorem step418305 : Forces 13 101 15 [1,9,0,3,12,8,0,4,14,6,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step377206 : Forces 13 101 14 [1,9,0,3,12,8,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step418302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418304⟩, True.intro⟩, step418305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303693 : Forces 13 101 13 [1,9,0,3,12,8,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377206
  decide +kernel

theorem step418306 : Forces 13 101 15 [1,9,0,3,0,8,12,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418307 : Forces 13 101 15 [1,9,14,3,0,8,12,4,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step438542 : Forces 13 101 16 [1,9,0,3,14,8,12,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438543 : Forces 13 101 16 [1,9,15,3,14,8,12,4,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step438544 : Forces 13 101 16 [1,9,0,3,14,8,12,4,15,6,5,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step418308 : Forces 13 101 15 [1,9,0,3,14,8,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step438542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418309 : Forces 13 101 15 [1,9,0,3,0,8,12,4,14,6,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step377207 : Forces 13 101 14 [1,9,0,3,0,8,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step418306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418307⟩, True.intro⟩, step418308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303694 : Forces 13 101 13 [1,9,0,3,0,8,12,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377207
  decide +kernel

theorem step303695 : Forces 13 101 13 [1,9,0,3,0,8,0,4,12,6,5,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step211127 : Forces 13 101 12 [1,9,0,3,0,8,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step303691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303692⟩, True.intro⟩, step303693⟩, True.intro⟩, step303694⟩, True.intro⟩, step303695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134793 : Forces 13 101 11 [1,9,0,3,0,8,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step211127
  decide +kernel

theorem step74955 : Forces 13 101 10 [1,9,0,3,0,8,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step134793
  decide +kernel

theorem step74956 : Forces 13 101 10 [1,0,9,3,0,8,0,4,0,6,5,2] [] Required := by
  refine priced 10001 [(513,p 0xc98941524e622414818a3162882),(513,p 0xc94941120e61a314814a3122082),(256,p 0xb94941120e61a314814a3122082),(641,p 0x20e70a1082)] ?_
  decide +kernel

theorem step74957 : Forces 13 101 10 [1,0,0,3,9,8,0,4,0,6,5,2] [] Required := by
  refine priced 10004 [(192,p 0xc98941524e610728839079a3082),(385,p 0xc98941524e61072883906962882),(192,p 0xc98941324e61072883906962882),(193,p 0xc98941320e61072873905962882)] ?_
  decide +kernel

theorem step74958 : Forces 13 101 10 [1,0,0,3,0,8,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step74959 : Forces 13 101 10 [1,0,0,3,0,8,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step35161 : Forces 13 101 9 [1,0,0,3,0,8,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step74954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74955⟩, step74956⟩, True.intro⟩, step74957⟩, True.intro⟩, step74958⟩, True.intro⟩, step74959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35162 : Forces 13 101 9 [1,0,0,3,0,0,8,4,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(769,p 0x34529448a1082),(770,p 0x631838a1082),(384,p 0xa1082)] ?_
  decide +kernel

theorem step35163 : Forces 13 101 9 [1,0,0,3,0,0,0,4,8,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step15712 : Forces 13 101 8 [1,0,0,3,0,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step35157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35158⟩, step35159⟩, True.intro⟩, step35160⟩, step35161⟩, step35162⟩, True.intro⟩, step35163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7237 : Forces 13 101 7 [1,0,0,3,0,0,0,4,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15712
  decide +kernel

theorem step2887 : Forces 13 101 6 [1,0,0,3,0,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step7230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7231⟩, step7232⟩, True.intro⟩, step7233⟩, step7234⟩, step7235⟩, True.intro⟩, step7236⟩, step7237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2888 : Forces 13 101 6 [1,0,0,3,0,0,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d34472905962882),(1,p 0x32c98a4934d13c62904922082),(1,p 0xc98a51344f34529038e1882)] ?_
  decide +kernel

theorem step15713 : Forces 13 101 8 [1,5,0,3,0,0,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

end Pure13L101
