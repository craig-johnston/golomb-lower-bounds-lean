import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89385 : Forces 13 101 10 [1,6,8,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step151996 : Forces 13 101 11 [1,6,8,9,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step232241 : Forces 13 101 12 [1,6,8,9,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step326942 : Forces 13 101 13 [1,6,8,9,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step326943 : Forces 13 101 13 [1,6,8,9,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step393099 : Forces 13 101 14 [1,6,8,9,10,11,0,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393100 : Forces 13 101 14 [1,6,8,9,10,11,13,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step393101 : Forces 13 101 14 [1,6,8,9,10,11,0,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step326944 : Forces 13 101 13 [1,6,8,9,10,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393100⟩, True.intro⟩, True.intro⟩, step393101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326945 : Forces 13 101 13 [1,6,8,9,10,11,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232242 : Forces 13 101 12 [1,6,8,9,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326943⟩, True.intro⟩, step326944⟩, step326945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232243 : Forces 13 101 12 [1,6,8,9,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232244 : Forces 13 101 12 [1,6,8,9,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232245 : Forces 13 101 12 [1,6,8,9,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151997 : Forces 13 101 11 [1,6,8,9,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232242⟩, step232243⟩, True.intro⟩, step232244⟩, step232245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232246 : Forces 13 101 12 [1,6,8,9,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step326946 : Forces 13 101 13 [1,6,8,9,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step326947 : Forces 13 101 13 [1,6,8,9,11,10,12,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a50),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step393102 : Forces 13 101 14 [1,6,8,9,11,10,0,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393103 : Forces 13 101 14 [1,6,8,9,11,10,13,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step393104 : Forces 13 101 14 [1,6,8,9,11,10,0,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step326948 : Forces 13 101 13 [1,6,8,9,11,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393103⟩, True.intro⟩, True.intro⟩, step393104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326949 : Forces 13 101 13 [1,6,8,9,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232247 : Forces 13 101 12 [1,6,8,9,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326947⟩, True.intro⟩, step326948⟩, step326949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232248 : Forces 13 101 12 [1,6,8,9,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232249 : Forces 13 101 12 [1,6,8,9,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232250 : Forces 13 101 12 [1,6,8,9,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151998 : Forces 13 101 11 [1,6,8,9,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232247⟩, True.intro⟩, step232248⟩, True.intro⟩, step232249⟩, step232250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151999 : Forces 13 101 11 [1,6,8,9,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152000 : Forces 13 101 11 [1,6,8,9,0,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152001 : Forces 13 101 11 [1,6,8,9,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89386 : Forces 13 101 10 [1,6,8,9,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step151996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151997⟩, step151998⟩, step151999⟩, True.intro⟩, step152000⟩, step152001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152002 : Forces 13 101 11 [1,6,8,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step232251 : Forces 13 101 12 [1,6,8,10,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step326950 : Forces 13 101 13 [1,6,8,10,9,11,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step326951 : Forces 13 101 13 [1,6,8,10,9,11,12,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step393105 : Forces 13 101 14 [1,6,8,10,9,11,0,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393106 : Forces 13 101 14 [1,6,8,10,9,11,13,4,12,0,3,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step393107 : Forces 13 101 14 [1,6,8,10,9,11,0,4,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326952 : Forces 13 101 13 [1,6,8,10,9,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393106⟩, True.intro⟩, True.intro⟩, step393107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326953 : Forces 13 101 13 [1,6,8,10,9,11,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232252 : Forces 13 101 12 [1,6,8,10,9,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326951⟩, True.intro⟩, step326952⟩, step326953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232253 : Forces 13 101 12 [1,6,8,10,9,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232254 : Forces 13 101 12 [1,6,8,10,9,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232255 : Forces 13 101 12 [1,6,8,10,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152003 : Forces 13 101 11 [1,6,8,10,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232252⟩, step232253⟩, True.intro⟩, step232254⟩, step232255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232256 : Forces 13 101 12 [1,6,8,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step232257 : Forces 13 101 12 [1,6,8,11,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step232258 : Forces 13 101 12 [1,6,8,0,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232259 : Forces 13 101 12 [1,6,8,0,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232260 : Forces 13 101 12 [1,6,8,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152004 : Forces 13 101 11 [1,6,8,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232257⟩, True.intro⟩, True.intro⟩, step232258⟩, True.intro⟩, step232259⟩, step232260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152005 : Forces 13 101 11 [1,6,8,0,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152006 : Forces 13 101 11 [1,6,8,0,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152007 : Forces 13 101 11 [1,6,8,0,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89387 : Forces 13 101 10 [1,6,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152003⟩, True.intro⟩, step152004⟩, step152005⟩, True.intro⟩, step152006⟩, step152007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152008 : Forces 13 101 11 [1,6,8,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step232261 : Forces 13 101 12 [1,6,8,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step326954 : Forces 13 101 13 [1,6,8,10,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step326955 : Forces 13 101 13 [1,6,8,10,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step393108 : Forces 13 101 14 [1,6,8,10,11,9,0,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393109 : Forces 13 101 14 [1,6,8,10,11,9,13,4,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step393110 : Forces 13 101 14 [1,6,8,10,11,9,0,4,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326956 : Forces 13 101 13 [1,6,8,10,11,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393109⟩, True.intro⟩, True.intro⟩, step393110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326957 : Forces 13 101 13 [1,6,8,10,11,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232262 : Forces 13 101 12 [1,6,8,10,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326955⟩, True.intro⟩, step326956⟩, step326957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232263 : Forces 13 101 12 [1,6,8,10,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232264 : Forces 13 101 12 [1,6,8,10,0,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232265 : Forces 13 101 12 [1,6,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152009 : Forces 13 101 11 [1,6,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232262⟩, True.intro⟩, step232263⟩, True.intro⟩, step232264⟩, step232265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232266 : Forces 13 101 12 [1,6,8,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step232267 : Forces 13 101 12 [1,6,8,11,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step232268 : Forces 13 101 12 [1,6,8,0,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232269 : Forces 13 101 12 [1,6,8,0,10,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232270 : Forces 13 101 12 [1,6,8,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152010 : Forces 13 101 11 [1,6,8,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232267⟩, True.intro⟩, True.intro⟩, step232268⟩, True.intro⟩, step232269⟩, step232270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152011 : Forces 13 101 11 [1,6,8,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152012 : Forces 13 101 11 [1,6,8,0,0,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152013 : Forces 13 101 11 [1,6,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89388 : Forces 13 101 10 [1,6,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152009⟩, step152010⟩, True.intro⟩, step152011⟩, True.intro⟩, step152012⟩, step152013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152014 : Forces 13 101 11 [1,6,8,0,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step232271 : Forces 13 101 12 [1,6,8,10,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step326958 : Forces 13 101 13 [1,6,8,10,11,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326959 : Forces 13 101 13 [1,6,8,10,11,12,9,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step326960 : Forces 13 101 13 [1,6,8,10,11,0,9,4,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step326961 : Forces 13 101 13 [1,6,8,10,11,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232272 : Forces 13 101 12 [1,6,8,10,11,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326959⟩, True.intro⟩, True.intro⟩, step326960⟩, step326961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232273 : Forces 13 101 12 [1,6,8,10,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step232274 : Forces 13 101 12 [1,6,8,10,0,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232275 : Forces 13 101 12 [1,6,8,10,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152015 : Forces 13 101 11 [1,6,8,10,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232272⟩, step232273⟩, True.intro⟩, True.intro⟩, step232274⟩, step232275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232276 : Forces 13 101 12 [1,6,8,0,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step326962 : Forces 13 101 13 [1,6,8,11,10,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326963 : Forces 13 101 13 [1,6,8,11,10,12,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step326964 : Forces 13 101 13 [1,6,8,11,10,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step326965 : Forces 13 101 13 [1,6,8,11,10,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232277 : Forces 13 101 12 [1,6,8,11,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326963⟩, True.intro⟩, True.intro⟩, step326964⟩, step326965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326966 : Forces 13 101 13 [1,6,8,0,10,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step326967 : Forces 13 101 13 [1,6,8,12,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step326968 : Forces 13 101 13 [1,6,8,0,10,11,9,4,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step326969 : Forces 13 101 13 [1,6,8,0,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232278 : Forces 13 101 12 [1,6,8,0,10,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326968⟩, step326969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232279 : Forces 13 101 12 [1,6,8,0,10,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232280 : Forces 13 101 12 [1,6,8,0,10,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152016 : Forces 13 101 11 [1,6,8,0,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232277⟩, True.intro⟩, step232278⟩, True.intro⟩, True.intro⟩, step232279⟩, step232280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232281 : Forces 13 101 12 [1,6,8,0,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step232282 : Forces 13 101 12 [1,6,8,11,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step326970 : Forces 13 101 13 [1,6,8,0,11,10,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step326971 : Forces 13 101 13 [1,6,8,12,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step326972 : Forces 13 101 13 [1,6,8,0,11,10,9,4,12,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step326973 : Forces 13 101 13 [1,6,8,0,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232283 : Forces 13 101 12 [1,6,8,0,11,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326972⟩, step326973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232284 : Forces 13 101 12 [1,6,8,0,0,10,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232285 : Forces 13 101 12 [1,6,8,0,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152017 : Forces 13 101 11 [1,6,8,0,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232282⟩, step232283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232284⟩, step232285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152018 : Forces 13 101 11 [1,6,8,0,0,0,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152019 : Forces 13 101 11 [1,6,8,0,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89389 : Forces 13 101 10 [1,6,8,0,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152015⟩, step152016⟩, step152017⟩, True.intro⟩, True.intro⟩, step152018⟩, step152019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152020 : Forces 13 101 11 [1,6,8,0,0,0,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step232286 : Forces 13 101 12 [1,6,8,10,0,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step326974 : Forces 13 101 13 [1,6,8,10,11,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step448745 : Forces 13 101 17 [1,6,8,10,11,12,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448746 : Forces 13 101 17 [1,6,8,10,11,12,16,4,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step448747 : Forces 13 101 17 [1,6,8,10,11,12,0,4,9,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442703 : Forces 13 101 16 [1,6,8,10,11,12,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448746⟩, True.intro⟩, True.intro⟩, step448747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427538 : Forces 13 101 15 [1,6,8,10,11,12,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442703
  decide +kernel

theorem step393111 : Forces 13 101 14 [1,6,8,10,11,12,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427538
  decide +kernel

theorem step326975 : Forces 13 101 13 [1,6,8,10,11,12,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393111
  decide +kernel

theorem step326976 : Forces 13 101 13 [1,6,8,10,11,0,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step326977 : Forces 13 101 13 [1,6,8,10,11,0,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232287 : Forces 13 101 12 [1,6,8,10,11,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326975⟩, step326976⟩, True.intro⟩, True.intro⟩, step326977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326978 : Forces 13 101 13 [1,6,8,10,0,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step448748 : Forces 13 101 17 [1,6,8,10,12,11,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450403 : Forces 13 101 18 [1,6,8,10,12,11,16,4,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450404 : Forces 13 101 18 [1,6,8,10,12,11,16,4,9,17,3,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step448749 : Forces 13 101 17 [1,6,8,10,12,11,16,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step450403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448750 : Forces 13 101 17 [1,6,8,10,12,11,0,4,9,16,3,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step442704 : Forces 13 101 16 [1,6,8,10,12,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448749⟩, True.intro⟩, True.intro⟩, step448750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427539 : Forces 13 101 15 [1,6,8,10,12,11,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442704
  decide +kernel

theorem step393112 : Forces 13 101 14 [1,6,8,10,12,11,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427539
  decide +kernel

theorem step326979 : Forces 13 101 13 [1,6,8,10,12,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393112
  decide +kernel

theorem step326980 : Forces 13 101 13 [1,6,8,10,0,11,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step326981 : Forces 13 101 13 [1,6,8,10,0,11,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232288 : Forces 13 101 12 [1,6,8,10,0,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326979⟩, True.intro⟩, step326980⟩, True.intro⟩, True.intro⟩, step326981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232289 : Forces 13 101 12 [1,6,8,10,0,0,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step232290 : Forces 13 101 12 [1,6,8,10,0,0,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152021 : Forces 13 101 11 [1,6,8,10,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232287⟩, step232288⟩, step232289⟩, True.intro⟩, True.intro⟩, step232290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232291 : Forces 13 101 12 [1,6,8,0,10,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step326982 : Forces 13 101 13 [1,6,8,11,10,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step448751 : Forces 13 101 17 [1,6,8,11,10,12,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448752 : Forces 13 101 17 [1,6,8,11,10,12,16,4,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step448753 : Forces 13 101 17 [1,6,8,11,10,12,0,4,9,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442705 : Forces 13 101 16 [1,6,8,11,10,12,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448752⟩, True.intro⟩, True.intro⟩, step448753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427540 : Forces 13 101 15 [1,6,8,11,10,12,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442705
  decide +kernel

theorem step393113 : Forces 13 101 14 [1,6,8,11,10,12,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427540
  decide +kernel

theorem step326983 : Forces 13 101 13 [1,6,8,11,10,12,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393113
  decide +kernel

theorem step326984 : Forces 13 101 13 [1,6,8,11,10,0,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step326985 : Forces 13 101 13 [1,6,8,11,10,0,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232292 : Forces 13 101 12 [1,6,8,11,10,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326983⟩, step326984⟩, True.intro⟩, True.intro⟩, step326985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326986 : Forces 13 101 13 [1,6,8,0,10,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448754 : Forces 13 101 17 [1,6,8,12,10,11,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448755 : Forces 13 101 17 [1,6,8,12,10,11,16,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step448756 : Forces 13 101 17 [1,6,8,12,10,11,0,4,9,16,3,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step442706 : Forces 13 101 16 [1,6,8,12,10,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448755⟩, True.intro⟩, True.intro⟩, step448756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427541 : Forces 13 101 15 [1,6,8,12,10,11,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442706
  decide +kernel

theorem step393114 : Forces 13 101 14 [1,6,8,12,10,11,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427541
  decide +kernel

theorem step326987 : Forces 13 101 13 [1,6,8,12,10,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393114
  decide +kernel

theorem step326988 : Forces 13 101 13 [1,6,8,0,10,11,12,4,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step326989 : Forces 13 101 13 [1,6,8,0,10,11,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232293 : Forces 13 101 12 [1,6,8,0,10,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326987⟩, True.intro⟩, True.intro⟩, step326988⟩, True.intro⟩, True.intro⟩, step326989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232294 : Forces 13 101 12 [1,6,8,0,10,0,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232295 : Forces 13 101 12 [1,6,8,0,10,0,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152022 : Forces 13 101 11 [1,6,8,0,10,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232292⟩, True.intro⟩, step232293⟩, step232294⟩, True.intro⟩, True.intro⟩, step232295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232296 : Forces 13 101 12 [1,6,8,0,0,10,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step326990 : Forces 13 101 13 [1,6,8,11,0,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step448757 : Forces 13 101 17 [1,6,8,11,12,10,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448758 : Forces 13 101 17 [1,6,8,11,12,10,16,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 7 26 ?_
  decide +kernel

theorem step448759 : Forces 13 101 17 [1,6,8,11,12,10,0,4,9,16,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step442707 : Forces 13 101 16 [1,6,8,11,12,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448758⟩, True.intro⟩, True.intro⟩, step448759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427542 : Forces 13 101 15 [1,6,8,11,12,10,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442707
  decide +kernel

theorem step393115 : Forces 13 101 14 [1,6,8,11,12,10,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427542
  decide +kernel

theorem step326991 : Forces 13 101 13 [1,6,8,11,12,10,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393115
  decide +kernel

theorem step326992 : Forces 13 101 13 [1,6,8,11,0,10,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step326993 : Forces 13 101 13 [1,6,8,11,0,10,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232297 : Forces 13 101 12 [1,6,8,11,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326991⟩, True.intro⟩, step326992⟩, True.intro⟩, True.intro⟩, step326993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326994 : Forces 13 101 13 [1,6,8,0,11,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448760 : Forces 13 101 17 [1,6,8,12,11,10,0,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448761 : Forces 13 101 17 [1,6,8,12,11,10,16,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step448762 : Forces 13 101 17 [1,6,8,12,11,10,0,4,9,16,3,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step442708 : Forces 13 101 16 [1,6,8,12,11,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448761⟩, True.intro⟩, True.intro⟩, step448762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427543 : Forces 13 101 15 [1,6,8,12,11,10,0,4,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442708
  decide +kernel

theorem step393116 : Forces 13 101 14 [1,6,8,12,11,10,0,4,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427543
  decide +kernel

theorem step326995 : Forces 13 101 13 [1,6,8,12,11,10,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393116
  decide +kernel

theorem step326996 : Forces 13 101 13 [1,6,8,0,11,10,12,4,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step326997 : Forces 13 101 13 [1,6,8,0,11,10,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232298 : Forces 13 101 12 [1,6,8,0,11,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step326994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326995⟩, True.intro⟩, True.intro⟩, step326996⟩, True.intro⟩, True.intro⟩, step326997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232299 : Forces 13 101 12 [1,6,8,0,0,10,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232300 : Forces 13 101 12 [1,6,8,0,0,10,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152023 : Forces 13 101 11 [1,6,8,0,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232297⟩, step232298⟩, True.intro⟩, step232299⟩, True.intro⟩, True.intro⟩, step232300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152024 : Forces 13 101 11 [1,6,8,0,0,0,10,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152025 : Forces 13 101 11 [1,6,8,0,0,0,0,4,9,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89390 : Forces 13 101 10 [1,6,8,0,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152021⟩, step152022⟩, step152023⟩, step152024⟩, True.intro⟩, True.intro⟩, step152025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89391 : Forces 13 101 10 [1,6,8,0,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step43038 : Forces 13 101 9 [1,6,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89386⟩, step89387⟩, step89388⟩, step89389⟩, True.intro⟩, step89390⟩, step89391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89392 : Forces 13 101 10 [1,6,0,8,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step152026 : Forces 13 101 11 [1,6,9,8,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step232301 : Forces 13 101 12 [1,6,9,8,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step326998 : Forces 13 101 13 [1,6,9,8,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step326999 : Forces 13 101 13 [1,6,9,8,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327000 : Forces 13 101 13 [1,6,9,8,10,11,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327001 : Forces 13 101 13 [1,6,9,8,10,11,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232302 : Forces 13 101 12 [1,6,9,8,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step326998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326999⟩, True.intro⟩, step327000⟩, step327001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232303 : Forces 13 101 12 [1,6,9,8,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232304 : Forces 13 101 12 [1,6,9,8,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232305 : Forces 13 101 12 [1,6,9,8,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152027 : Forces 13 101 11 [1,6,9,8,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232302⟩, step232303⟩, True.intro⟩, step232304⟩, step232305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232306 : Forces 13 101 12 [1,6,9,8,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step327002 : Forces 13 101 13 [1,6,9,8,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327003 : Forces 13 101 13 [1,6,9,8,11,10,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327004 : Forces 13 101 13 [1,6,9,8,11,10,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327005 : Forces 13 101 13 [1,6,9,8,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232307 : Forces 13 101 12 [1,6,9,8,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327003⟩, True.intro⟩, step327004⟩, step327005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232308 : Forces 13 101 12 [1,6,9,8,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232309 : Forces 13 101 12 [1,6,9,8,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232310 : Forces 13 101 12 [1,6,9,8,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152028 : Forces 13 101 11 [1,6,9,8,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232307⟩, True.intro⟩, step232308⟩, True.intro⟩, step232309⟩, step232310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232311 : Forces 13 101 12 [1,6,9,8,0,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step327006 : Forces 13 101 13 [1,6,9,8,11,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327007 : Forces 13 101 13 [1,6,9,8,11,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step327008 : Forces 13 101 13 [1,6,9,8,11,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327009 : Forces 13 101 13 [1,6,9,8,11,0,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232312 : Forces 13 101 12 [1,6,9,8,11,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327007⟩, True.intro⟩, True.intro⟩, step327008⟩, step327009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232313 : Forces 13 101 12 [1,6,9,8,0,11,10,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step232314 : Forces 13 101 12 [1,6,9,8,0,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232315 : Forces 13 101 12 [1,6,9,8,0,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152029 : Forces 13 101 11 [1,6,9,8,0,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232312⟩, step232313⟩, True.intro⟩, True.intro⟩, step232314⟩, step232315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232316 : Forces 13 101 12 [1,6,9,8,0,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step327010 : Forces 13 101 13 [1,6,9,8,11,0,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step327011 : Forces 13 101 13 [1,6,9,8,11,12,0,4,10,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step327012 : Forces 13 101 13 [1,6,9,8,11,0,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327013 : Forces 13 101 13 [1,6,9,8,11,0,0,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232317 : Forces 13 101 12 [1,6,9,8,11,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327011⟩, step327012⟩, True.intro⟩, True.intro⟩, step327013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327014 : Forces 13 101 13 [1,6,9,8,0,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327015 : Forces 13 101 13 [1,6,9,8,12,11,0,4,10,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step327016 : Forces 13 101 13 [1,6,9,8,0,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327017 : Forces 13 101 13 [1,6,9,8,0,11,0,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232318 : Forces 13 101 12 [1,6,9,8,0,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327015⟩, True.intro⟩, step327016⟩, True.intro⟩, True.intro⟩, step327017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232319 : Forces 13 101 12 [1,6,9,8,0,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232320 : Forces 13 101 12 [1,6,9,8,0,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152030 : Forces 13 101 11 [1,6,9,8,0,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232317⟩, step232318⟩, step232319⟩, True.intro⟩, True.intro⟩, step232320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152031 : Forces 13 101 11 [1,6,9,8,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89393 : Forces 13 101 10 [1,6,9,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152027⟩, step152028⟩, step152029⟩, True.intro⟩, step152030⟩, step152031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152032 : Forces 13 101 11 [1,6,0,8,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step152033 : Forces 13 101 11 [1,6,10,8,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step232321 : Forces 13 101 12 [1,6,0,8,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232322 : Forces 13 101 12 [1,6,11,8,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step327018 : Forces 13 101 13 [1,6,0,8,9,10,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327019 : Forces 13 101 13 [1,6,12,8,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327020 : Forces 13 101 13 [1,6,0,8,9,10,11,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327021 : Forces 13 101 13 [1,6,0,8,9,10,11,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232323 : Forces 13 101 12 [1,6,0,8,9,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327020⟩, step327021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327022 : Forces 13 101 13 [1,6,0,8,9,10,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327023 : Forces 13 101 13 [1,6,12,8,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327024 : Forces 13 101 13 [1,6,0,8,9,10,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327025 : Forces 13 101 13 [1,6,0,8,9,10,0,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232324 : Forces 13 101 12 [1,6,0,8,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327024⟩, True.intro⟩, True.intro⟩, step327025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327026 : Forces 13 101 13 [1,6,0,8,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327027 : Forces 13 101 13 [1,6,12,8,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327028 : Forces 13 101 13 [1,6,0,8,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327029 : Forces 13 101 13 [1,6,0,8,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232325 : Forces 13 101 12 [1,6,0,8,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327028⟩, True.intro⟩, step327029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152034 : Forces 13 101 11 [1,6,0,8,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232323⟩, True.intro⟩, step232324⟩, step232325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232326 : Forces 13 101 12 [1,6,0,8,9,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step232327 : Forces 13 101 12 [1,6,11,8,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327030 : Forces 13 101 13 [1,6,0,8,9,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327031 : Forces 13 101 13 [1,6,12,8,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393117 : Forces 13 101 14 [1,6,0,8,9,11,10,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393118 : Forces 13 101 14 [1,6,13,8,9,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393119 : Forces 13 101 14 [1,6,0,8,9,11,10,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step327032 : Forces 13 101 13 [1,6,0,8,9,11,10,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327033 : Forces 13 101 13 [1,6,0,8,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232328 : Forces 13 101 12 [1,6,0,8,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327032⟩, step327033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327034 : Forces 13 101 13 [1,6,0,8,9,0,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393120 : Forces 13 101 14 [1,6,12,8,9,0,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393121 : Forces 13 101 14 [1,6,12,8,9,13,10,4,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step393122 : Forces 13 101 14 [1,6,12,8,9,0,10,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327035 : Forces 13 101 13 [1,6,12,8,9,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393123 : Forces 13 101 14 [1,6,0,8,9,12,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393124 : Forces 13 101 14 [1,6,13,8,9,12,10,4,11,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393125 : Forces 13 101 14 [1,6,0,8,9,12,10,4,11,13,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step327036 : Forces 13 101 13 [1,6,0,8,9,12,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327037 : Forces 13 101 13 [1,6,0,8,9,0,10,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232329 : Forces 13 101 12 [1,6,0,8,9,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327035⟩, True.intro⟩, True.intro⟩, step327036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232330 : Forces 13 101 12 [1,6,0,8,9,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152035 : Forces 13 101 11 [1,6,0,8,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232327⟩, True.intro⟩, True.intro⟩, step232328⟩, True.intro⟩, True.intro⟩, step232329⟩, step232330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232331 : Forces 13 101 12 [1,6,0,8,9,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step232332 : Forces 13 101 12 [1,6,11,8,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327038 : Forces 13 101 13 [1,6,0,8,9,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327039 : Forces 13 101 13 [1,6,12,8,9,11,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393126 : Forces 13 101 14 [1,6,0,8,9,11,12,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393127 : Forces 13 101 14 [1,6,13,8,9,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393128 : Forces 13 101 14 [1,6,0,8,9,11,12,4,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step327040 : Forces 13 101 13 [1,6,0,8,9,11,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327041 : Forces 13 101 13 [1,6,0,8,9,11,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232333 : Forces 13 101 12 [1,6,0,8,9,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327040⟩, True.intro⟩, True.intro⟩, step327041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327042 : Forces 13 101 13 [1,6,0,8,9,0,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393129 : Forces 13 101 14 [1,6,12,8,9,0,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step448763 : Forces 13 101 17 [1,6,12,8,9,13,11,4,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step448764 : Forces 13 101 17 [1,6,12,8,9,13,11,4,10,16,3,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step442709 : Forces 13 101 16 [1,6,12,8,9,13,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step448763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427544 : Forces 13 101 15 [1,6,12,8,9,13,11,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442709
  decide +kernel

theorem step393130 : Forces 13 101 14 [1,6,12,8,9,13,11,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427544
  decide +kernel

theorem step393131 : Forces 13 101 14 [1,6,12,8,9,0,11,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327043 : Forces 13 101 13 [1,6,12,8,9,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393132 : Forces 13 101 14 [1,6,0,8,9,12,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393133 : Forces 13 101 14 [1,6,13,8,9,12,11,4,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393134 : Forces 13 101 14 [1,6,0,8,9,12,11,4,10,13,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step327044 : Forces 13 101 13 [1,6,0,8,9,12,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327045 : Forces 13 101 13 [1,6,0,8,9,0,11,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232334 : Forces 13 101 12 [1,6,0,8,9,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327043⟩, True.intro⟩, True.intro⟩, step327044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232335 : Forces 13 101 12 [1,6,0,8,9,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152036 : Forces 13 101 11 [1,6,0,8,9,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232332⟩, True.intro⟩, True.intro⟩, step232333⟩, step232334⟩, True.intro⟩, True.intro⟩, step232335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232336 : Forces 13 101 12 [1,6,0,8,9,0,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step232337 : Forces 13 101 12 [1,6,11,8,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327046 : Forces 13 101 13 [1,6,0,8,9,11,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327047 : Forces 13 101 13 [1,6,12,8,9,11,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step427545 : Forces 13 101 15 [1,6,0,8,9,11,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427546 : Forces 13 101 15 [1,6,14,8,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step427547 : Forces 13 101 15 [1,6,0,8,9,11,12,4,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step393135 : Forces 13 101 14 [1,6,0,8,9,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327048 : Forces 13 101 13 [1,6,0,8,9,11,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393135
  decide +kernel

theorem step427548 : Forces 13 101 15 [1,6,0,8,9,11,0,4,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step427549 : Forces 13 101 15 [1,6,14,8,9,11,0,4,12,10,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step427550 : Forces 13 101 15 [1,6,0,8,9,11,14,4,12,10,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step393136 : Forces 13 101 14 [1,6,0,8,9,11,0,4,12,10,3,2] [] Required := by
  refine splitGap ?_ step427548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327049 : Forces 13 101 13 [1,6,0,8,9,11,0,4,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393136
  decide +kernel

theorem step232338 : Forces 13 101 12 [1,6,0,8,9,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327048⟩, True.intro⟩, step327049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232339 : Forces 13 101 12 [1,6,0,8,9,0,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232340 : Forces 13 101 12 [1,6,0,8,9,0,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152037 : Forces 13 101 11 [1,6,0,8,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232337⟩, True.intro⟩, True.intro⟩, step232338⟩, step232339⟩, True.intro⟩, step232340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89394 : Forces 13 101 10 [1,6,0,8,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152033⟩, True.intro⟩, True.intro⟩, step152034⟩, step152035⟩, True.intro⟩, step152036⟩, step152037⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
