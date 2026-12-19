import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58473 : Forces 13 101 10 [1,0,0,0,6,2,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step178072 : Forces 13 101 12 [1,9,0,0,6,2,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step266027 : Forces 13 101 13 [1,9,11,0,6,2,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step266028 : Forces 13 101 13 [1,9,11,12,6,2,0,5,0,0,4,3] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step266029 : Forces 13 101 13 [1,9,11,0,6,2,12,5,0,0,4,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step266030 : Forces 13 101 13 [1,9,11,0,6,2,0,5,12,0,4,3] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520992730939488c41862083102),(3,p 0xc98a48c520992730939478c41842082102)] ?_
  decide +kernel

theorem step355784 : Forces 13 101 14 [1,9,11,0,6,2,0,5,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step355785 : Forces 13 101 14 [1,9,11,13,6,2,0,5,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step355786 : Forces 13 101 14 [1,9,11,0,6,2,13,5,0,12,4,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step355787 : Forces 13 101 14 [1,9,11,0,6,2,0,5,13,12,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step266031 : Forces 13 101 13 [1,9,11,0,6,2,0,5,0,12,4,3] [] Required := by
  refine splitGap ?_ step355784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355785⟩, True.intro⟩, True.intro⟩, step355786⟩, True.intro⟩, step355787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178073 : Forces 13 101 12 [1,9,11,0,6,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step266027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266028⟩, True.intro⟩, True.intro⟩, step266029⟩, True.intro⟩, step266030⟩, step266031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178074 : Forces 13 101 12 [1,9,0,11,6,2,0,5,0,0,4,3] [] Required := by
  refine priced 9995 [(76,p 0x1964c4a0c98730c39449c844618830c2),(687,p 0x1964c4a0992730939441c83c618830c2)] ?_
  decide +kernel

theorem step178075 : Forces 13 101 12 [1,9,0,0,6,2,11,5,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step178076 : Forces 13 101 12 [1,9,0,0,6,2,0,5,11,0,4,3] [] Required := by
  refine priced 10001 [(741,p 0x19314918a41324e612728f34518828c2),(370,p 0x19314916a41320e610728d2c318818c2)] ?_
  decide +kernel

theorem step266032 : Forces 13 101 13 [1,9,0,0,6,2,0,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step355788 : Forces 13 101 14 [1,9,12,0,6,2,0,5,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step355789 : Forces 13 101 14 [1,9,12,13,6,2,0,5,0,11,4,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step355790 : Forces 13 101 14 [1,9,12,0,6,2,13,5,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step355791 : Forces 13 101 14 [1,9,12,0,6,2,0,5,13,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step266033 : Forces 13 101 13 [1,9,12,0,6,2,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step355788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355789⟩, True.intro⟩, True.intro⟩, step355790⟩, True.intro⟩, step355791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266034 : Forces 13 101 13 [1,9,0,12,6,2,0,5,0,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step266035 : Forces 13 101 13 [1,9,0,0,6,2,12,5,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step266036 : Forces 13 101 13 [1,9,0,0,6,2,0,5,12,11,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step178077 : Forces 13 101 12 [1,9,0,0,6,2,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step266032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266033⟩, step266034⟩, True.intro⟩, True.intro⟩, step266035⟩, True.intro⟩, step266036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110841 : Forces 13 101 11 [1,9,0,0,6,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step178072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178073⟩, step178074⟩, True.intro⟩, True.intro⟩, step178075⟩, True.intro⟩, step178076⟩, step178077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58474 : Forces 13 101 10 [1,9,0,0,6,2,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step110841
  decide +kernel

theorem step110842 : Forces 13 101 11 [1,0,9,0,6,2,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step266037 : Forces 13 101 13 [1,10,9,0,6,2,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step266038 : Forces 13 101 13 [1,10,9,12,6,2,0,5,0,0,4,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step266039 : Forces 13 101 13 [1,10,9,0,6,2,12,5,0,0,4,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step266040 : Forces 13 101 13 [1,10,9,0,6,2,0,5,12,0,4,3] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520992730939488c41862083102),(3,p 0xc98a48c520992730939478c41842082102)] ?_
  decide +kernel

theorem step266041 : Forces 13 101 13 [1,10,9,0,6,2,0,5,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step178078 : Forces 13 101 12 [1,10,9,0,6,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step266037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266038⟩, True.intro⟩, True.intro⟩, step266039⟩, True.intro⟩, step266040⟩, step266041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110843 : Forces 13 101 11 [1,10,9,0,6,2,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step178078
  decide +kernel

theorem step110844 : Forces 13 101 11 [1,0,9,10,6,2,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step110845 : Forces 13 101 11 [1,0,9,0,6,2,10,5,0,0,4,3] [] Required := by
  refine priced 9998 [(381,p 0x1964c4a0524e25261292911c831a3082),(466,p 0x659292812938d14830e1882),(975,p 0xca64a5014840e1882),(212,p 0x25290a1082)] ?_
  decide +kernel

theorem step110846 : Forces 13 101 11 [1,0,9,0,6,2,0,5,10,0,4,3] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41324e612728f18831a3082),(667,p 0x19314918a41324e612728d1883122082),(222,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step110847 : Forces 13 101 11 [1,0,9,0,6,2,0,5,0,10,4,3] [] Required := by
  refine priced 9999 [(339,p 0xc98941528e612729118831a3082),(508,p 0xc98941324e610728f1883122082),(170,p 0xa92941120e610728d10830e1882)] ?_
  decide +kernel

theorem step58475 : Forces 13 101 10 [1,0,9,0,6,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step110842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110843⟩, True.intro⟩, step110844⟩, True.intro⟩, True.intro⟩, step110845⟩, True.intro⟩, step110846⟩, step110847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58476 : Forces 13 101 10 [1,0,0,9,6,2,0,5,0,0,4,3] [] Required := by
  refine priced 9998 [(192,p 0x32c98941524e612728839079a3082),(481,p 0x32c98941524e61272883906962882),(192,p 0x32c98941320e61072883906962882),(770,p 0xb52838a1082)] ?_
  decide +kernel

theorem step58477 : Forces 13 101 10 [1,0,0,0,6,2,9,5,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step58478 : Forces 13 101 10 [1,0,0,0,6,2,0,5,9,0,4,3] [] Required := by
  refine priced 21 [(1,p 0x32629231482e51cc24e51e69a3082),(1,p 0x32629231482649cc20e51a6922082)] ?_
  decide +kernel

theorem step58479 : Forces 13 101 10 [1,0,0,0,6,2,0,5,0,9,4,3] [] Required := by
  refine priced 9999 [(278,p 0x1931282a51cc24e52269a3082),(555,p 0x1931282649cc20e51e6922082),(278,p 0x1525282241cc1ce51a48e1882),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step26877 : Forces 13 101 9 [1,0,0,0,6,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step58473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58474⟩, step58475⟩, step58476⟩, True.intro⟩, True.intro⟩, step58477⟩, True.intro⟩, step58478⟩, step58479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12280 : Forces 13 101 8 [1,0,0,0,6,2,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step26877
  decide +kernel

theorem step5401 : Forces 13 101 7 [1,0,0,0,6,2,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12280
  decide +kernel

theorem step5402 : Forces 13 101 7 [1,0,0,0,0,2,6,5,0,0,4,3] [] Required := by
  refine priced 9999 [(476,p 0x659312818938c4989a689a3082),(476,p 0x194c94a069648e1882),(477,p 0x1925291238e1882)] ?_
  decide +kernel

theorem step5403 : Forces 13 101 7 [1,0,0,0,0,2,0,5,6,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step26878 : Forces 13 101 9 [1,0,0,0,0,2,0,5,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step178079 : Forces 13 101 12 [1,8,0,0,0,2,0,5,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step266042 : Forces 13 101 13 [1,8,11,0,0,2,0,5,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step407288 : Forces 13 101 15 [1,8,11,12,0,2,0,5,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433558 : Forces 13 101 16 [1,8,11,12,14,2,0,5,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433559 : Forces 13 101 16 [1,8,11,12,14,2,15,5,0,6,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step433560 : Forces 13 101 16 [1,8,11,12,14,2,0,5,15,6,4,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step407289 : Forces 13 101 15 [1,8,11,12,14,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step433558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433559⟩, True.intro⟩, step433560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407290 : Forces 13 101 15 [1,8,11,12,0,2,14,5,0,6,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step407291 : Forces 13 101 15 [1,8,11,12,0,2,0,5,14,6,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step355792 : Forces 13 101 14 [1,8,11,12,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step407288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407289⟩, True.intro⟩, step407290⟩, True.intro⟩, step407291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266043 : Forces 13 101 13 [1,8,11,12,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step355792
  decide +kernel

theorem step266044 : Forces 13 101 13 [1,8,11,0,12,2,0,5,0,6,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x1929282241cc1ce51a2106),(1111,p 0x2a4a504483982108),(4445,p 0x2108)] ?_
  decide +kernel

theorem step266045 : Forces 13 101 13 [1,8,11,0,0,2,12,5,0,6,4,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step266046 : Forces 13 101 13 [1,8,11,0,0,2,0,5,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step178080 : Forces 13 101 12 [1,8,11,0,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step266042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266043⟩, step266044⟩, True.intro⟩, step266045⟩, True.intro⟩, step266046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266047 : Forces 13 101 13 [1,8,0,11,0,2,0,5,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step407292 : Forces 13 101 15 [1,8,12,11,0,2,0,5,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433561 : Forces 13 101 16 [1,8,12,11,14,2,0,5,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433562 : Forces 13 101 16 [1,8,12,11,14,2,15,5,0,6,4,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step433563 : Forces 13 101 16 [1,8,12,11,14,2,0,5,15,6,4,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step407293 : Forces 13 101 15 [1,8,12,11,14,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step433561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433562⟩, True.intro⟩, step433563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407294 : Forces 13 101 15 [1,8,12,11,0,2,14,5,0,6,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step407295 : Forces 13 101 15 [1,8,12,11,0,2,0,5,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step355793 : Forces 13 101 14 [1,8,12,11,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step407292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407293⟩, True.intro⟩, step407294⟩, True.intro⟩, step407295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266048 : Forces 13 101 13 [1,8,12,11,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step355793
  decide +kernel

theorem step433564 : Forces 13 101 16 [1,8,0,11,12,2,0,5,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433565 : Forces 13 101 16 [1,8,15,11,12,2,0,5,0,6,4,3] [] Required := by
  refine collision 1 3 3 5 23 ?_
  decide +kernel

theorem step433566 : Forces 13 101 16 [1,8,0,11,12,2,15,5,0,6,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step433567 : Forces 13 101 16 [1,8,0,11,12,2,0,5,15,6,4,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step407296 : Forces 13 101 15 [1,8,0,11,12,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step433564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433566⟩, True.intro⟩, step433567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355794 : Forces 13 101 14 [1,8,0,11,12,2,0,5,0,6,4,3] [] Required := by
  refine advance 4 6 ?_ step407296
  decide +kernel

theorem step266049 : Forces 13 101 13 [1,8,0,11,12,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step355794
  decide +kernel

theorem step266050 : Forces 13 101 13 [1,8,0,11,0,2,12,5,0,6,4,3] [] Required := by
  refine priced 10000 [(333,p 0x64c4a04a4e252622314824418820c2),(1334,p 0x5494a0314a24318818c2),(2666,p 0x12948629418c6)] ?_
  decide +kernel

theorem step266051 : Forces 13 101 13 [1,8,0,11,0,2,0,5,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178081 : Forces 13 101 12 [1,8,0,11,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step266047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266048⟩, True.intro⟩, step266049⟩, True.intro⟩, step266050⟩, True.intro⟩, step266051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178082 : Forces 13 101 12 [1,8,0,0,11,2,0,5,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step178083 : Forces 13 101 12 [1,8,0,0,0,2,11,5,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step178084 : Forces 13 101 12 [1,8,0,0,0,2,0,5,11,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110848 : Forces 13 101 11 [1,8,0,0,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step178079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178080⟩, step178081⟩, step178082⟩, True.intro⟩, step178083⟩, True.intro⟩, step178084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58480 : Forces 13 101 10 [1,8,0,0,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step110848
  decide +kernel

theorem step26879 : Forces 13 101 9 [1,8,0,0,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step58480
  decide +kernel

theorem step58481 : Forces 13 101 10 [1,0,8,0,0,2,0,5,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step58482 : Forces 13 101 10 [1,9,8,0,0,2,0,5,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step58483 : Forces 13 101 10 [1,0,8,9,0,2,0,5,0,6,4,3] [] Required := by
  refine priced 9999 [(556,p 0xc98941320e622314818a3122082),(277,p 0xc98941120e61e314818a3122082),(278,p 0xc96941120e61e314818a3122082),(833,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step58484 : Forces 13 101 10 [1,0,8,0,9,2,0,5,0,6,4,3] [] Required := by
  refine priced 10002 [(455,p 0xc98941324e610728d1883122082),(519,p 0xc96941120e610728d1883122082),(390,p 0xa92941120e60e728d10830e1882),(649,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step58485 : Forces 13 101 10 [1,0,8,0,0,2,9,5,0,6,4,3] [] Required := by
  refine priced 10002 [(296,p 0xc98940c49c624c4d120831a3082),(207,p 0xc98940c49c624c4cf1883122082),(1450,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step58486 : Forces 13 101 10 [1,0,8,0,0,2,0,5,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step26880 : Forces 13 101 9 [1,0,8,0,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step58481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58482⟩, True.intro⟩, step58483⟩, step58484⟩, True.intro⟩, step58485⟩, True.intro⟩, step58486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58487 : Forces 13 101 10 [1,0,0,8,0,2,0,5,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step58488 : Forces 13 101 10 [1,9,0,8,0,2,0,5,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step178085 : Forces 13 101 12 [1,0,9,8,0,2,0,5,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step407297 : Forces 13 101 15 [1,11,9,8,0,2,0,5,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step407298 : Forces 13 101 15 [1,11,9,8,14,2,0,5,0,6,4,3] [] Required := by
  refine priced 16 [(1,p 0x192d282241cc),(3,p 0x1525282241cc)] ?_
  decide +kernel

theorem step407299 : Forces 13 101 15 [1,11,9,8,0,2,14,5,0,6,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step407300 : Forces 13 101 15 [1,11,9,8,0,2,0,5,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step355795 : Forces 13 101 14 [1,11,9,8,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step407297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407298⟩, True.intro⟩, step407299⟩, True.intro⟩, step407300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266052 : Forces 13 101 13 [1,11,9,8,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step355795
  decide +kernel

theorem step178086 : Forces 13 101 12 [1,11,9,8,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step266052
  decide +kernel

theorem step178087 : Forces 13 101 12 [1,0,9,8,11,2,0,5,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step178088 : Forces 13 101 12 [1,0,9,8,0,2,11,5,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step178089 : Forces 13 101 12 [1,0,9,8,0,2,0,5,11,6,4,3] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step110849 : Forces 13 101 11 [1,0,9,8,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step178085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step178086⟩, True.intro⟩, True.intro⟩, step178087⟩, True.intro⟩, step178088⟩, True.intro⟩, step178089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58489 : Forces 13 101 10 [1,0,9,8,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step110849
  decide +kernel

theorem step58490 : Forces 13 101 10 [1,0,0,8,9,2,0,5,0,6,4,3] [] Required := by
  refine priced 9999 [(278,p 0xc98941528e612728839069a3082),(555,p 0xc98941324e61072873906922082),(278,p 0x5494a0890730739448e1882),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step58491 : Forces 13 101 10 [1,0,0,8,0,2,9,5,0,6,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c524c4482906922082),(1429,p 0x12948629448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step58492 : Forces 13 101 10 [1,0,0,8,0,2,0,5,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26881 : Forces 13 101 9 [1,0,0,8,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step58487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58488⟩, step58489⟩, True.intro⟩, step58490⟩, True.intro⟩, step58491⟩, True.intro⟩, step58492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26882 : Forces 13 101 9 [1,0,0,0,8,2,0,5,0,6,4,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step26883 : Forces 13 101 9 [1,0,0,0,0,2,8,5,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step26884 : Forces 13 101 9 [1,0,0,0,0,2,0,5,8,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step12281 : Forces 13 101 8 [1,0,0,0,0,2,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step26878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26879⟩, step26880⟩, step26881⟩, step26882⟩, True.intro⟩, step26883⟩, True.intro⟩, step26884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5404 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step12281
  decide +kernel

theorem step5405 : Forces 13 101 7 [1,0,0,0,0,2,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step5406 : Forces 13 101 7 [1,6,0,0,0,2,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26885 : Forces 13 101 9 [1,0,6,0,0,2,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step110850 : Forces 13 101 11 [1,8,6,0,0,2,0,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110851 : Forces 13 101 11 [1,8,6,10,0,2,0,0,5,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step178090 : Forces 13 101 12 [1,8,6,0,10,2,0,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step178091 : Forces 13 101 12 [1,8,6,11,10,2,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step178092 : Forces 13 101 12 [1,8,6,0,10,2,11,0,5,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x16a5084202108),(3334,p 0x14a5084202108),(3333,p 0x84202108)] ?_
  decide +kernel

theorem step355796 : Forces 13 101 14 [1,8,6,0,10,2,0,11,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355797 : Forces 13 101 14 [1,8,6,13,10,2,0,11,5,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step355798 : Forces 13 101 14 [1,8,6,0,10,2,13,11,5,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step355799 : Forces 13 101 14 [1,8,6,0,10,2,0,11,5,13,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step266053 : Forces 13 101 13 [1,8,6,0,10,2,0,11,5,0,4,3] [] Required := by
  refine splitGap ?_ step355796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355797⟩, True.intro⟩, True.intro⟩, step355798⟩, True.intro⟩, True.intro⟩, step355799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178093 : Forces 13 101 12 [1,8,6,0,10,2,0,11,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step266053
  decide +kernel

theorem step178094 : Forces 13 101 12 [1,8,6,0,10,2,0,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110852 : Forces 13 101 11 [1,8,6,0,10,2,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step178090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178091⟩, True.intro⟩, True.intro⟩, step178092⟩, step178093⟩, True.intro⟩, step178094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178095 : Forces 13 101 12 [1,8,6,0,0,2,10,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step178096 : Forces 13 101 12 [1,8,6,11,0,2,10,0,5,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step178097 : Forces 13 101 12 [1,8,6,0,11,2,10,0,5,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x16a5084202108),(3334,p 0x14a5084202108),(3333,p 0x84202108)] ?_
  decide +kernel

theorem step178098 : Forces 13 101 12 [1,8,6,0,0,2,10,11,5,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e68841842082102),(1428,p 0x294a1a2108)] ?_
  decide +kernel

theorem step178099 : Forces 13 101 12 [1,8,6,0,0,2,10,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110853 : Forces 13 101 11 [1,8,6,0,0,2,10,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step178095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178096⟩, step178097⟩, True.intro⟩, True.intro⟩, step178098⟩, True.intro⟩, step178099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110854 : Forces 13 101 11 [1,8,6,0,0,2,0,10,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step110855 : Forces 13 101 11 [1,8,6,0,0,2,0,0,5,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step58493 : Forces 13 101 10 [1,8,6,0,0,2,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step110850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110851⟩, step110852⟩, True.intro⟩, step110853⟩, step110854⟩, True.intro⟩, step110855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26886 : Forces 13 101 9 [1,8,6,0,0,2,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58493
  decide +kernel

theorem step26887 : Forces 13 101 9 [1,0,6,8,0,2,0,0,5,0,4,3] [] Required := by
  refine priced 10000 [(108,p 0x32629265324e61e394818a31a3082),(322,p 0x3262925d324e61e394818a3122082),(215,p 0x3262925d324e61e314818a3122082),(323,p 0x3262924d324e61e314818a3122082),(107,p 0x3262924d324e61a314818a3122082),(430,p 0x192d4926990730d18a4122082)] ?_
  decide +kernel

theorem step58494 : Forces 13 101 10 [1,0,6,0,8,2,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step58495 : Forces 13 101 10 [1,9,6,0,8,2,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step58496 : Forces 13 101 10 [1,0,6,9,8,2,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step58497 : Forces 13 101 10 [1,0,6,0,8,2,9,0,5,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x1931492a4a0e250610828f1883122082),(625,p 0xc98a493210710830d10830e1882),(417,p 0x529421080a1082),(417,p 0x21080a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step58498 : Forces 13 101 10 [1,0,6,0,8,2,0,9,5,0,4,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a41728e612728f18831a3082),(1,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step58499 : Forces 13 101 10 [1,0,6,0,8,2,0,0,5,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26888 : Forces 13 101 9 [1,0,6,0,8,2,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step58494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58495⟩, True.intro⟩, step58496⟩, True.intro⟩, True.intro⟩, step58497⟩, step58498⟩, True.intro⟩, step58499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58500 : Forces 13 101 10 [1,0,6,0,0,2,8,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step58501 : Forces 13 101 10 [1,9,6,0,0,2,8,0,5,0,4,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step58502 : Forces 13 101 10 [1,0,6,9,0,2,8,0,5,0,4,3] [] Required := by
  refine priced 10001 [(145,p 0x19314932620e310626494824a31e3882),(109,p 0x193149264a0e250622394818a3122082),(1195,p 0xc98a493250710830f18a4122082),(218,p 0x21080a1082)] ?_
  decide +kernel

theorem step58503 : Forces 13 101 10 [1,0,6,0,9,2,8,0,5,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x1931492a4a0e250610828f1883122082),(625,p 0xc98a493210710830d10830e1882),(417,p 0x529421080a1082),(417,p 0x21080a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step58504 : Forces 13 101 10 [1,0,6,0,0,2,8,9,5,0,4,3] [] Required := by
  refine priced 10005 [(143,p 0x19314918a40c51c628c65320831e3882),(143,p 0x19314918a40c51c628c5511c831a3082),(857,p 0x3262923cd1083122082)] ?_
  decide +kernel

theorem step58505 : Forces 13 101 10 [1,0,6,0,0,2,8,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step26889 : Forces 13 101 9 [1,0,6,0,0,2,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step58500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58501⟩, True.intro⟩, step58502⟩, step58503⟩, True.intro⟩, True.intro⟩, step58504⟩, True.intro⟩, step58505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26890 : Forces 13 101 9 [1,0,6,0,0,2,0,8,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc44d1883122082)] ?_
  decide +kernel

theorem step26891 : Forces 13 101 9 [1,0,6,0,0,2,0,0,5,8,4,3] [] Required := by
  refine priced 10004 [(91,p 0xcb261cc5d11c831a3082),(35,p 0xcb261cc44d1883122082),(463,p 0xba641cc3cd1883122082),(71,p 0x9a641cc3cd1083122082),(463,p 0x9a241cc3cd1083122082),(725,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step12282 : Forces 13 101 8 [1,0,6,0,0,2,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step26885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26886⟩, True.intro⟩, step26887⟩, step26888⟩, True.intro⟩, step26889⟩, step26890⟩, True.intro⟩, step26891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5407 : Forces 13 101 7 [1,0,6,0,0,2,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12282
  decide +kernel

theorem step5408 : Forces 13 101 7 [1,0,0,6,0,2,0,0,5,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082)] ?_
  decide +kernel

theorem step5409 : Forces 13 101 7 [1,0,0,0,6,2,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(426,p 0x64c524caa49cc24e51e69a3082),(212,p 0x64c524ca649cc24e51e6922082),(639,p 0x64c5249a241cc1ce51a48e1882),(638,p 0x38a1082),(319,p 0xa1082)] ?_
  decide +kernel

theorem step5410 : Forces 13 101 7 [1,0,0,0,0,2,6,0,5,0,4,3] [] Required := by
  refine priced 50 [(2,p 0x64c524a92838941889e5922082),(4,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882),(2,p 0x629438a1082)] ?_
  decide +kernel

theorem step5411 : Forces 13 101 7 [1,0,0,0,0,2,0,6,5,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step5412 : Forces 13 101 7 [1,0,0,0,0,2,0,0,5,6,4,3] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step2013 : Forces 13 101 6 [1,0,0,0,0,2,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step5405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5406⟩, step5407⟩, step5408⟩, step5409⟩, True.intro⟩, step5410⟩, step5411⟩, True.intro⟩, step5412⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
