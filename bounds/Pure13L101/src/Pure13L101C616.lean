import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2707 : Forces 13 101 6 [1,0,0,0,4,0,0,3,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d320c51e5962882),(1,p 0x64c62ccb24a504d11cc51a4922082),(1,p 0x64c62cca64a5044f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2708 : Forces 13 101 6 [1,5,0,0,4,0,0,3,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step2709 : Forces 13 101 6 [1,0,5,0,4,0,0,3,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a990628d1883162882),(222,p 0x326316659312826990628d1883162882),(126,p 0x3263166592d2826890628d1483162882),(159,p 0x326316657292826890628b1483162882),(601,p 0x32631665325282288c628910830e1882),(32,p 0xc98c5994c94a088c630910830e1882),(31,p 0x64c62ca92949118c60e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2710 : Forces 13 101 6 [1,0,0,5,4,0,0,3,0,0,2,0] [] Required := by
  refine priced 10000 [(370,p 0x32631665931282699062883105962882),(371,p 0x32631665931282699062873105962882),(370,p 0x3263166572d282689062873105962882)] ?_
  decide +kernel

theorem step2711 : Forces 13 101 6 [1,0,0,0,4,5,0,3,0,0,2,0] [] Required := by
  refine priced 9998 [(714,p 0x32631665931282e51cc24e52269a3082),(715,p 0xc98c58b52838a1082),(714,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2712 : Forces 13 101 6 [1,0,0,0,4,0,5,3,0,0,2,0] [] Required := by
  refine priced 9998 [(659,p 0x326316659312818939324c5227962882),(110,p 0x326316653252812939120c51a5962882),(220,p 0x19318b32992940f18c51638e1882),(1099,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2713 : Forces 13 101 6 [1,0,0,0,4,0,0,3,5,0,2,0] [] Required := by
  refine priced 82 [(1,p 0x32631664c52462905d324c5226962882),(3,p 0x32631664c52462905d324c51e6962882),(1,p 0x32631664c52462904d320c51e5962882),(3,p 0x32631664c52462904d320c51a5962882),(2,p 0x64c62c529434631438e1882)] ?_
  decide +kernel

theorem step2714 : Forces 13 101 6 [1,0,0,0,4,0,0,3,0,5,2,0] [] Required := by
  refine priced 50 [(1,p 0x326316318a32625065320c51e5962882),(2,p 0x326316318a3262504d320c51e5962882),(1,p 0x326316318a3262504d120c51a5962882),(1,p 0x326316318a32625045120c51658e1882),(2,p 0x64c62c631444d18c51638e1882),(3,p 0x64c62c63143cd18c51238a1082)] ?_
  decide +kernel

theorem step6640 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step6641 : Forces 13 101 7 [1,6,0,0,4,0,0,3,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step30115 : Forces 13 101 9 [1,0,6,0,4,0,0,3,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117873 : Forces 13 101 11 [1,8,6,0,4,0,0,3,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117874 : Forces 13 101 11 [1,8,6,10,4,0,0,3,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step117875 : Forces 13 101 11 [1,8,6,0,4,10,0,3,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step187933 : Forces 13 101 12 [1,8,6,0,4,0,10,3,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187934 : Forces 13 101 12 [1,8,6,11,4,0,10,3,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step187935 : Forces 13 101 12 [1,8,6,0,4,11,10,3,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step187936 : Forces 13 101 12 [1,8,6,0,4,0,10,3,11,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step187937 : Forces 13 101 12 [1,8,6,0,4,0,10,3,0,11,2,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117876 : Forces 13 101 11 [1,8,6,0,4,0,10,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step187933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187934⟩, True.intro⟩, step187935⟩, True.intro⟩, True.intro⟩, step187936⟩, step187937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117877 : Forces 13 101 11 [1,8,6,0,4,0,0,3,10,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x19314918a4174c931478c41852082902),(1,p 0x19314918a4134c831468a41852082902)] ?_
  decide +kernel

theorem step117878 : Forces 13 101 11 [1,8,6,0,4,0,0,3,0,10,2,5] [] Required := by
  refine priced 9998 [(833,p 0xc98941344831468c41852082902),(834,p 0x99294113c63142908),(416,p 0x4c94a079a318a)] ?_
  decide +kernel

theorem step63860 : Forces 13 101 10 [1,8,6,0,4,0,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step117873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117874⟩, True.intro⟩, step117875⟩, step117876⟩, True.intro⟩, step117877⟩, step117878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30116 : Forces 13 101 9 [1,8,6,0,4,0,0,3,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63860
  decide +kernel

theorem step30117 : Forces 13 101 9 [1,0,6,8,4,0,0,3,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step30118 : Forces 13 101 9 [1,0,6,0,4,8,0,3,0,0,2,5] [] Required := by
  refine priced 10001 [(417,p 0x32c98941324e612728d1883162882),(416,p 0x32c98941320e610728d1883162882),(417,p 0xca64a5044839839ca14840e1882),(417,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step30119 : Forces 13 101 9 [1,0,6,0,4,0,8,3,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x32c98940b49c990628f1883162882),(715,p 0x194c94a078e628b10830e1882)] ?_
  decide +kernel

theorem step30120 : Forces 13 101 9 [1,0,6,0,4,0,0,3,8,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step30121 : Forces 13 101 9 [1,0,6,0,4,0,0,3,0,8,2,5] [] Required := by
  refine priced 9998 [(408,p 0x1931282e890628f1883162882),(408,p 0x19312826890628d1883162882),(204,p 0x19312826890628d1483122082),(511,p 0x44d18c50a1082),(612,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step13867 : Forces 13 101 8 [1,0,6,0,4,0,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step30115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30116⟩, True.intro⟩, step30117⟩, True.intro⟩, step30118⟩, step30119⟩, True.intro⟩, step30120⟩, step30121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6642 : Forces 13 101 7 [1,0,6,0,4,0,0,3,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13867
  decide +kernel

theorem step6643 : Forces 13 101 7 [1,0,0,6,4,0,0,3,0,0,2,5] [] Required := by
  refine priced 10003 [(123,p 0x65931282e990628831069a3082),(554,p 0x65931282e99062883106962882),(92,p 0x65931282699062873106962882),(123,p 0x6592d282289062873106962882),(93,p 0x1925292268c62863105962882)] ?_
  decide +kernel

theorem step6644 : Forces 13 101 7 [1,0,0,0,4,6,0,3,0,0,2,5] [] Required := by
  refine priced 9998 [(714,p 0x65931282e51cc24e52269a3082),(715,p 0xb52838a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step6645 : Forces 13 101 7 [1,0,0,0,4,0,6,3,0,0,2,5] [] Required := by
  refine priced 9998 [(34,p 0x659312818939320c5227962882),(656,p 0x659312818939320c5226962882),(34,p 0x659312816939320c5226962882),(310,p 0x32992941120c51648e1882),(138,p 0x629418c61238a1082),(207,p 0x1238a1082),(1138,p 0x38a1082)] ?_
  decide +kernel

theorem step6646 : Forces 13 101 7 [1,0,0,0,4,0,0,3,6,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6647 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,6,2,5] [] Required := by
  refine priced 10003 [(417,p 0x32625055120c51a6962882),(208,p 0x32625055120c51a5962882),(417,p 0x3262504d120c51a5922082),(1041,p 0x44d18c51238a1082),(209,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2715 : Forces 13 101 6 [1,0,0,0,4,0,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step6640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6641⟩, step6642⟩, step6643⟩, True.intro⟩, step6644⟩, step6645⟩, True.intro⟩, step6646⟩, step6647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step882 : Forces 13 101 5 [1,0,0,0,4,0,0,3,0,0,2,0] [] Required := by
  refine splitGap ?_ step2707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2708⟩, step2709⟩, step2710⟩, True.intro⟩, step2711⟩, step2712⟩, True.intro⟩, step2713⟩, step2714⟩, True.intro⟩, step2715⟩
  decide +kernel

theorem step2716 : Forces 13 101 6 [1,0,0,0,0,4,0,3,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504c939889e5962882),(1,p 0x64c62ccb24a504c839879a4922082),(1,p 0x64c62cca64a5044739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2717 : Forces 13 101 6 [1,5,0,0,0,4,0,3,0,0,2,0] [] Required := by
  refine priced 10000 [(333,p 0x32631665931282e59cc45134618830c2),(292,p 0x32631665931282649cc44d34518828c2),(42,p 0x32631665931282649cc44d24418820c2),(166,p 0x3263166572d282241cc3cd24418820c2),(334,p 0x32631665325282241cc34b24318818c2),(166,p 0x32631665325282239cc3491c318818c2),(4667,p 0x6318)] ?_
  decide +kernel

theorem step2718 : Forces 13 101 6 [1,0,5,0,0,4,0,3,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a49cc44d1883162882),(222,p 0x32631665931282649cc44d1883162882),(126,p 0x3263166592d282641cc44d1483162882),(159,p 0x32631665729282641cc44b1483162882),(601,p 0x32631665325282241cc34910830e1882),(32,p 0xc98c5994c94a041ce2c910830e1882),(31,p 0x3263165494a441ce14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2719 : Forces 13 101 6 [1,0,0,5,0,4,0,3,0,0,2,0] [] Required := by
  refine priced 10004 [(500,p 0x32631665931282e59cc44829069a3082),(56,p 0x32631665931282649cc44829069a3082),(222,p 0x3263166592d282641cc3462904922082),(333,p 0x32631665325282241cc3462904922082),(111,p 0x3263162d4a0a1082),(445,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2720 : Forces 13 101 6 [1,0,0,0,5,4,0,3,0,0,2,0] [] Required := by
  refine priced 9998 [(714,p 0x32631665931282e51cc24e52269a3082),(715,p 0xc98c58b52838a1082),(714,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2721 : Forces 13 101 6 [1,0,0,0,0,4,5,3,0,0,2,0] [] Required := by
  refine priced 9998 [(126,p 0x326316659312818938c4989a69a24082),(264,p 0x326316659312818938c4989a28922082),(353,p 0x32631665325281293894987964922082),(554,p 0xc98c5994c94a069648e1882),(38,p 0x3263166494a459248a1082),(202,p 0x3263166494a459238a1082),(352,p 0x3263165c94a459238a1082)] ?_
  decide +kernel

theorem step2722 : Forces 13 101 6 [1,0,0,0,0,4,0,3,5,0,2,0] [] Required := by
  refine priced 73 [(1,p 0x32631664c524629064c3989a279a3082),(1,p 0x32631664c52462905cb39899e69a3082),(3,p 0x32631664c52462904c939889e5962882),(1,p 0x32631664c52462904c939889a5962882),(1,p 0x32631664c52462904c939869a4922082),(6,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2723 : Forces 13 101 6 [1,0,0,0,0,4,0,3,0,5,2,0] [] Required := by
  refine priced 10000 [(185,p 0x326316318a3262504c939889a6922082),(741,p 0x326316318a32625044839889a6922082),(185,p 0x326316318a32625044839889a4922082),(741,p 0xc98c58c6284a5244839869238a1082),(741,p 0x19318b1238a1082),(185,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step6648 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step6649 : Forces 13 101 7 [1,6,0,0,0,4,0,3,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6650 : Forces 13 101 7 [1,0,6,0,0,4,0,3,0,0,2,5] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x6592d282641cc44d1883122082),(455,p 0x65325282241cc34910830e1882),(454,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step30122 : Forces 13 101 9 [1,0,0,6,0,4,0,3,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step117879 : Forces 13 101 11 [1,8,0,6,0,4,0,3,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117880 : Forces 13 101 11 [1,8,10,6,0,4,0,3,0,0,2,5] [] Required := by
  refine priced 10002 [(278,p 0x1964c4a0992731120a40c51852882942),(555,p 0x65931282649cc3c62902946),(834,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step117881 : Forces 13 101 11 [1,8,0,6,10,4,0,3,0,0,2,5] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step117882 : Forces 13 101 11 [1,8,0,6,0,4,10,3,0,0,2,5] [] Required := by
  refine priced 10001 [(217,p 0x1964c4a0624e312626414844618830c2),(218,p 0x1964c4a0524e252622414834418820c2),(435,p 0xcae525025271e314824418820c2),(652,p 0x65325281a294824318818c2)] ?_
  decide +kernel

theorem step117883 : Forces 13 101 11 [1,8,0,6,0,4,0,3,10,0,2,5] [] Required := by
  refine priced 82 [(1,p 0x19314918a41724e626414834618830c2),(4,p 0x19314918a41324e62231482c518828c2),(4,p 0x19314916a41324e62231482c418820c2),(1,p 0x18a51320e61a294824418820c2)] ?_
  decide +kernel

theorem step187938 : Forces 13 101 12 [1,8,0,6,0,4,0,3,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187939 : Forces 13 101 12 [1,8,11,6,0,4,0,3,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step187940 : Forces 13 101 12 [1,8,0,6,11,4,0,3,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step187941 : Forces 13 101 12 [1,8,0,6,0,4,11,3,0,10,2,5] [] Required := by
  refine priced 10000 [(513,p 0x64c4a0524e252622414834418820c2),(256,p 0x64b4a04a4e25262231482c418820c2),(1026,p 0x1325281a294824318818c2)] ?_
  decide +kernel

theorem step187942 : Forces 13 101 12 [1,8,0,6,0,4,0,3,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117884 : Forces 13 101 11 [1,8,0,6,0,4,0,3,0,10,2,5] [] Required := by
  refine splitGap ?_ step187938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187939⟩, True.intro⟩, step187940⟩, True.intro⟩, step187941⟩, True.intro⟩, step187942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63861 : Forces 13 101 10 [1,8,0,6,0,4,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step117879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117880⟩, True.intro⟩, step117881⟩, True.intro⟩, step117882⟩, True.intro⟩, step117883⟩, step117884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30123 : Forces 13 101 9 [1,8,0,6,0,4,0,3,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63861
  decide +kernel

theorem step30124 : Forces 13 101 9 [1,0,8,6,0,4,0,3,0,0,2,5] [] Required := by
  refine priced 10000 [(43,p 0x32c98941324e62241481ca31a3082),(302,p 0x32c98941324e622394818a3122082),(258,p 0x32c96941324e61e314818a3122082),(431,p 0x32c94941320e61e314818a3122082),(604,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step30125 : Forces 13 101 9 [1,0,0,6,8,4,0,3,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30126 : Forces 13 101 9 [1,0,0,6,0,4,8,3,0,0,2,5] [] Required := by
  refine priced 10002 [(46,p 0x32c98940c49c624c4c929089e3882),(415,p 0x32c98940c49c5a4c4482907962882),(737,p 0x195494a04a4e3c62904922082),(277,p 0xb52838a1082)] ?_
  decide +kernel

theorem step30127 : Forces 13 101 9 [1,0,0,6,0,4,0,3,8,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step30128 : Forces 13 101 9 [1,0,0,6,0,4,0,3,0,8,2,5] [] Required := by
  refine priced 10001 [(167,p 0x1931282649cc4472906922082),(583,p 0x1931282641cc4472906922082),(167,p 0x1931282641cc4462905922082),(83,p 0x1729282241cc3462904922082),(583,p 0x1325282241cc34529048e1882),(834,p 0xa1082)] ?_
  decide +kernel

theorem step13868 : Forces 13 101 8 [1,0,0,6,0,4,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step30122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30123⟩, step30124⟩, True.intro⟩, step30125⟩, True.intro⟩, step30126⟩, True.intro⟩, step30127⟩, step30128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6651 : Forces 13 101 7 [1,0,0,6,0,4,0,3,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13868
  decide +kernel

theorem step6652 : Forces 13 101 7 [1,0,0,0,6,4,0,3,0,0,2,5] [] Required := by
  refine priced 9998 [(714,p 0x65931282e51cc24e52269a3082),(715,p 0xb52838a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step6653 : Forces 13 101 7 [1,0,0,0,0,4,6,3,0,0,2,5] [] Required := by
  refine priced 10004 [(211,p 0x659312818938c4989a689a3082),(315,p 0x6592d2812938949889a4922082),(185,p 0x653252812938949869648e1882),(1131,p 0x194c94a069638e1882),(184,p 0x174c94a069238e1882)] ?_
  decide +kernel

theorem step6654 : Forces 13 101 7 [1,0,0,0,0,4,0,3,6,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6655 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,6,2,5] [] Required := by
  refine priced 10000 [(333,p 0x32625054939889e6922082),(667,p 0x32625044839889a5922082),(333,p 0x2a4a5044839869648e1882),(1334,p 0x739c59238a1082)] ?_
  decide +kernel

theorem step2724 : Forces 13 101 6 [1,0,0,0,0,4,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step6648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6649⟩, step6650⟩, step6651⟩, step6652⟩, True.intro⟩, step6653⟩, True.intro⟩, step6654⟩, step6655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step883 : Forces 13 101 5 [1,0,0,0,0,4,0,3,0,0,2,0] [] Required := by
  refine splitGap ?_ step2716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2717⟩, step2718⟩, step2719⟩, step2720⟩, True.intro⟩, step2721⟩, True.intro⟩, step2722⟩, step2723⟩, True.intro⟩, step2724⟩
  decide +kernel

theorem step884 : Forces 13 101 5 [1,0,0,0,0,0,4,3,0,0,2,0] [] Required := by
  refine priced 10001 [(481,p 0x64c62ccb262503127268a27962882),(96,p 0x64c62ccb262503127268a25962882),(769,p 0x64c62cca64a5025272269648e1882),(192,p 0xc98c59725291a59238e1882),(193,p 0xc98c58b52859238a1082),(577,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step885 : Forces 13 101 5 [1,0,0,0,0,0,0,3,4,0,2,0] [] Required := by
  refine priced 10005 [(39,p 0x64c62cc98a48c520cae99e5962882),(827,p 0x64c62cc98a48c5209a689e5962882),(38,p 0x64c62cc98a48c5209a689a5922082),(138,p 0x64c62cc98a48c5209a689a4922082),(48,p 0x64c62cc98a48c5209a66924922082),(56,p 0x64c62c9a269238e1882),(219,p 0xc98c58631838e1882)] ?_
  decide +kernel

theorem step886 : Forces 13 101 5 [1,0,0,0,0,0,0,3,0,4,2,0] [] Required := by
  refine priced 10000 [(196,p 0x64c62c631464c4a0ba289a6962882),(882,p 0x64c62c631464c4a08a289a5922082),(197,p 0x64c62c63145494a08a269648e1882),(196,p 0x19318b18c5094a48a269648e1882),(98,p 0xc98c58c62889a59238e1882),(588,p 0x19318b18c51134b10840a1082)] ?_
  decide +kernel

theorem step2725 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e5962882),(1,p 0x196494a09a279a4922082),(1,p 0x194c94a089e69638e1882)] ?_
  decide +kernel

theorem step2726 : Forces 13 101 6 [1,5,0,0,0,0,0,3,0,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

end Pure13L101
