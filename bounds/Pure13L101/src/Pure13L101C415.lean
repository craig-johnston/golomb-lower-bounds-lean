import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59810 : Forces 13 101 10 [1,5,0,8,0,0,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59811 : Forces 13 101 10 [1,5,9,8,0,0,0,2,0,0,3,4] [] Required := by
  refine priced 10002 [(426,p 0x32c9894134d118a40c51852882942),(212,p 0xcae5a504d13462902946),(1277,p 0x65325282279a2948),(851,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step112313 : Forces 13 101 11 [1,5,0,8,9,0,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112314 : Forces 13 101 11 [1,5,10,8,9,0,0,2,0,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32b9694134483143188)] ?_
  decide +kernel

theorem step179824 : Forces 13 101 12 [1,5,0,8,9,10,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179825 : Forces 13 101 12 [1,5,11,8,9,10,0,2,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step267719 : Forces 13 101 13 [1,5,0,8,9,10,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step267720 : Forces 13 101 13 [1,5,12,8,9,10,11,2,0,0,3,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step267721 : Forces 13 101 13 [1,5,0,8,9,10,11,2,12,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step267722 : Forces 13 101 13 [1,5,0,8,9,10,11,2,0,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179826 : Forces 13 101 12 [1,5,0,8,9,10,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267721⟩, step267722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179827 : Forces 13 101 12 [1,5,0,8,9,10,0,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step267723 : Forces 13 101 13 [1,5,0,8,9,10,0,2,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267724 : Forces 13 101 13 [1,5,12,8,9,10,0,2,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step267725 : Forces 13 101 13 [1,5,0,8,9,10,12,2,0,11,3,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step267726 : Forces 13 101 13 [1,5,0,8,9,10,0,2,12,11,3,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step179828 : Forces 13 101 12 [1,5,0,8,9,10,0,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step267723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267725⟩, True.intro⟩, step267726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112315 : Forces 13 101 11 [1,5,0,8,9,10,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179826⟩, True.intro⟩, step179827⟩, step179828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179829 : Forces 13 101 12 [1,5,0,8,9,0,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179830 : Forces 13 101 12 [1,5,11,8,9,0,10,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step357290 : Forces 13 101 14 [1,5,0,8,9,11,10,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357291 : Forces 13 101 14 [1,5,13,8,9,11,10,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step357292 : Forces 13 101 14 [1,5,0,8,9,11,10,2,13,0,3,4] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step357293 : Forces 13 101 14 [1,5,0,8,9,11,10,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267727 : Forces 13 101 13 [1,5,0,8,9,11,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357292⟩, step357293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179831 : Forces 13 101 12 [1,5,0,8,9,11,10,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267727
  decide +kernel

theorem step179832 : Forces 13 101 12 [1,5,0,8,9,0,10,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step357294 : Forces 13 101 14 [1,5,0,8,9,0,10,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357295 : Forces 13 101 14 [1,5,13,8,9,0,10,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step433813 : Forces 13 101 16 [1,5,0,8,9,13,10,2,0,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433814 : Forces 13 101 16 [1,5,15,8,9,13,10,2,0,11,3,4] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step433815 : Forces 13 101 16 [1,5,0,8,9,13,10,2,15,11,3,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step408035 : Forces 13 101 15 [1,5,0,8,9,13,10,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step433813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357296 : Forces 13 101 14 [1,5,0,8,9,13,10,2,0,11,3,4] [] Required := by
  refine advance 9 11 ?_ step408035
  decide +kernel

theorem step357297 : Forces 13 101 14 [1,5,0,8,9,0,10,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step267728 : Forces 13 101 13 [1,5,0,8,9,0,10,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357295⟩, True.intro⟩, True.intro⟩, step357296⟩, True.intro⟩, True.intro⟩, step357297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179833 : Forces 13 101 12 [1,5,0,8,9,0,10,2,0,11,3,4] [] Required := by
  refine advance 6 8 ?_ step267728
  decide +kernel

theorem step112316 : Forces 13 101 11 [1,5,0,8,9,0,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179830⟩, True.intro⟩, True.intro⟩, step179831⟩, True.intro⟩, True.intro⟩, step179832⟩, step179833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112317 : Forces 13 101 11 [1,5,0,8,9,0,0,2,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step112318 : Forces 13 101 11 [1,5,0,8,9,0,0,2,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step59812 : Forces 13 101 10 [1,5,0,8,9,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112314⟩, True.intro⟩, True.intro⟩, step112315⟩, step112316⟩, True.intro⟩, step112317⟩, step112318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112319 : Forces 13 101 11 [1,5,0,8,0,9,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179834 : Forces 13 101 12 [1,5,10,8,0,9,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step179835 : Forces 13 101 12 [1,5,10,8,11,9,0,2,0,0,3,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step179836 : Forces 13 101 12 [1,5,10,8,0,9,11,2,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step267729 : Forces 13 101 13 [1,5,10,8,0,9,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step267730 : Forces 13 101 13 [1,5,10,8,12,9,0,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step267731 : Forces 13 101 13 [1,5,10,8,0,9,12,2,11,0,3,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step267732 : Forces 13 101 13 [1,5,10,8,0,9,0,2,11,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179837 : Forces 13 101 12 [1,5,10,8,0,9,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267730⟩, True.intro⟩, step267731⟩, True.intro⟩, True.intro⟩, step267732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179838 : Forces 13 101 12 [1,5,10,8,0,9,0,2,0,11,3,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step112320 : Forces 13 101 11 [1,5,10,8,0,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179835⟩, True.intro⟩, step179836⟩, True.intro⟩, step179837⟩, step179838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179839 : Forces 13 101 12 [1,5,0,8,10,9,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179840 : Forces 13 101 12 [1,5,11,8,10,9,0,2,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step267733 : Forces 13 101 13 [1,5,0,8,10,9,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step267734 : Forces 13 101 13 [1,5,12,8,10,9,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step267735 : Forces 13 101 13 [1,5,0,8,10,9,11,2,12,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step267736 : Forces 13 101 13 [1,5,0,8,10,9,11,2,0,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179841 : Forces 13 101 12 [1,5,0,8,10,9,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267735⟩, step267736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179842 : Forces 13 101 12 [1,5,0,8,10,9,0,2,11,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179843 : Forces 13 101 12 [1,5,0,8,10,9,0,2,0,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112321 : Forces 13 101 11 [1,5,0,8,10,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179841⟩, True.intro⟩, step179842⟩, step179843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179844 : Forces 13 101 12 [1,5,0,8,0,9,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step179845 : Forces 13 101 12 [1,5,11,8,0,9,10,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step179846 : Forces 13 101 12 [1,5,0,8,11,9,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step408036 : Forces 13 101 15 [1,5,0,8,0,9,10,2,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408037 : Forces 13 101 15 [1,5,14,8,0,9,10,2,11,0,3,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step408038 : Forces 13 101 15 [1,5,0,8,14,9,10,2,11,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408039 : Forces 13 101 15 [1,5,0,8,0,9,10,2,11,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step357298 : Forces 13 101 14 [1,5,0,8,0,9,10,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step408036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408037⟩, True.intro⟩, step408038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267737 : Forces 13 101 13 [1,5,0,8,0,9,10,2,11,0,3,4] [] Required := by
  refine advance 7 9 ?_ step357298
  decide +kernel

theorem step179847 : Forces 13 101 12 [1,5,0,8,0,9,10,2,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267737
  decide +kernel

theorem step357299 : Forces 13 101 14 [1,5,0,8,0,9,10,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357300 : Forces 13 101 14 [1,5,13,8,0,9,10,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357301 : Forces 13 101 14 [1,5,0,8,13,9,10,2,0,11,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step357302 : Forces 13 101 14 [1,5,0,8,0,9,10,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step267738 : Forces 13 101 13 [1,5,0,8,0,9,10,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357300⟩, True.intro⟩, step357301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179848 : Forces 13 101 12 [1,5,0,8,0,9,10,2,0,11,3,4] [] Required := by
  refine advance 6 8 ?_ step267738
  decide +kernel

theorem step112322 : Forces 13 101 11 [1,5,0,8,0,9,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179845⟩, True.intro⟩, step179846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179847⟩, step179848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179849 : Forces 13 101 12 [1,5,0,8,0,9,0,2,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357303 : Forces 13 101 14 [1,5,11,8,0,9,0,2,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step357304 : Forces 13 101 14 [1,5,11,8,13,9,0,2,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step357305 : Forces 13 101 14 [1,5,11,8,0,9,13,2,10,0,3,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step357306 : Forces 13 101 14 [1,5,11,8,0,9,0,2,10,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step267739 : Forces 13 101 13 [1,5,11,8,0,9,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step357303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357304⟩, True.intro⟩, step357305⟩, True.intro⟩, True.intro⟩, step357306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179850 : Forces 13 101 12 [1,5,11,8,0,9,0,2,10,0,3,4] [] Required := by
  refine advance 7 9 ?_ step267739
  decide +kernel

theorem step179851 : Forces 13 101 12 [1,5,0,8,11,9,0,2,10,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179852 : Forces 13 101 12 [1,5,0,8,0,9,11,2,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step179853 : Forces 13 101 12 [1,5,0,8,0,9,0,2,10,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112323 : Forces 13 101 11 [1,5,0,8,0,9,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step179849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179850⟩, True.intro⟩, step179851⟩, True.intro⟩, step179852⟩, True.intro⟩, True.intro⟩, step179853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179854 : Forces 13 101 12 [1,5,0,8,0,9,0,2,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179855 : Forces 13 101 12 [1,5,11,8,0,9,0,2,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step267740 : Forces 13 101 13 [1,5,0,8,11,9,0,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267741 : Forces 13 101 13 [1,5,12,8,11,9,0,2,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433816 : Forces 13 101 16 [1,5,0,8,11,9,12,2,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433817 : Forces 13 101 16 [1,5,15,8,11,9,12,2,0,10,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433818 : Forces 13 101 16 [1,5,0,8,11,9,12,2,15,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408040 : Forces 13 101 15 [1,5,0,8,11,9,12,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step433816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357307 : Forces 13 101 14 [1,5,0,8,11,9,12,2,0,10,3,4] [] Required := by
  refine advance 6 8 ?_ step408040
  decide +kernel

theorem step267742 : Forces 13 101 13 [1,5,0,8,11,9,12,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357307
  decide +kernel

theorem step267743 : Forces 13 101 13 [1,5,0,8,11,9,0,2,12,10,3,4] [] Required := by
  refine priced 10002 [(471,p 0xb92730839441c834518828c2),(117,p 0x990730739439c82c518820c2),(118,p 0x990730739439c82c418820c2),(118,p 0x4c839839ca24418820c2),(117,p 0x44839839ca24418820c2),(353,p 0x2241cc24418820c2)] ?_
  decide +kernel

theorem step179856 : Forces 13 101 12 [1,5,0,8,11,9,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267742⟩, True.intro⟩, step267743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179857 : Forces 13 101 12 [1,5,0,8,0,9,11,2,0,10,3,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step179858 : Forces 13 101 12 [1,5,0,8,0,9,0,2,11,10,3,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112324 : Forces 13 101 11 [1,5,0,8,0,9,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step179854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179855⟩, True.intro⟩, step179856⟩, True.intro⟩, step179857⟩, True.intro⟩, step179858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59813 : Forces 13 101 10 [1,5,0,8,0,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112320⟩, True.intro⟩, step112321⟩, True.intro⟩, step112322⟩, True.intro⟩, step112323⟩, step112324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112325 : Forces 13 101 11 [1,5,0,8,0,0,9,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step112326 : Forces 13 101 11 [1,5,10,8,0,0,9,2,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step267744 : Forces 13 101 13 [1,5,0,8,10,0,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267745 : Forces 13 101 13 [1,5,12,8,10,0,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step357308 : Forces 13 101 14 [1,5,0,8,10,12,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357309 : Forces 13 101 14 [1,5,13,8,10,12,9,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step357310 : Forces 13 101 14 [1,5,0,8,10,12,9,2,13,0,3,4] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step408041 : Forces 13 101 15 [1,5,0,8,10,12,9,2,0,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408042 : Forces 13 101 15 [1,5,14,8,10,12,9,2,0,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step408043 : Forces 13 101 15 [1,5,0,8,10,12,9,2,14,13,3,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357311 : Forces 13 101 14 [1,5,0,8,10,12,9,2,0,13,3,4] [] Required := by
  refine splitGap ?_ step408041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267746 : Forces 13 101 13 [1,5,0,8,10,12,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357310⟩, step357311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267747 : Forces 13 101 13 [1,5,0,8,10,0,9,2,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step357312 : Forces 13 101 14 [1,5,0,8,10,0,9,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357313 : Forces 13 101 14 [1,5,13,8,10,0,9,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408044 : Forces 13 101 15 [1,5,0,8,10,13,9,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408045 : Forces 13 101 15 [1,5,14,8,10,13,9,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408046 : Forces 13 101 15 [1,5,0,8,10,13,9,2,14,12,3,4] [] Required := by
  refine collision 3 6 7 11 31 ?_
  decide +kernel

theorem step357314 : Forces 13 101 14 [1,5,0,8,10,13,9,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357315 : Forces 13 101 14 [1,5,0,8,10,0,9,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267748 : Forces 13 101 13 [1,5,0,8,10,0,9,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357313⟩, True.intro⟩, True.intro⟩, step357314⟩, True.intro⟩, True.intro⟩, step357315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179859 : Forces 13 101 12 [1,5,0,8,10,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267745⟩, True.intro⟩, True.intro⟩, step267746⟩, True.intro⟩, True.intro⟩, step267747⟩, step267748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112327 : Forces 13 101 11 [1,5,0,8,10,0,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179859
  decide +kernel

theorem step267749 : Forces 13 101 13 [1,5,0,8,0,10,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267750 : Forces 13 101 13 [1,5,12,8,0,10,9,2,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step357316 : Forces 13 101 14 [1,5,0,8,12,10,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357317 : Forces 13 101 14 [1,5,13,8,12,10,9,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step357318 : Forces 13 101 14 [1,5,0,8,12,10,9,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357319 : Forces 13 101 14 [1,5,0,8,12,10,9,2,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267751 : Forces 13 101 13 [1,5,0,8,12,10,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357318⟩, step357319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357320 : Forces 13 101 14 [1,5,0,8,0,10,9,2,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357321 : Forces 13 101 14 [1,5,13,8,0,10,9,2,12,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step357322 : Forces 13 101 14 [1,5,0,8,13,10,9,2,12,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step357323 : Forces 13 101 14 [1,5,0,8,0,10,9,2,12,13,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step267752 : Forces 13 101 13 [1,5,0,8,0,10,9,2,12,0,3,4] [] Required := by
  refine splitGap ?_ step357320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357321⟩, True.intro⟩, step357322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267753 : Forces 13 101 13 [1,5,0,8,0,10,9,2,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step179860 : Forces 13 101 12 [1,5,0,8,0,10,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267750⟩, True.intro⟩, step267751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267752⟩, step267753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112328 : Forces 13 101 11 [1,5,0,8,0,10,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179860
  decide +kernel

theorem step112329 : Forces 13 101 11 [1,5,0,8,0,0,9,2,10,0,3,4] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40b51c9a231482c518828c2),(434,p 0x294a1a294a1c318818c2),(870,p 0x34529418c6),(869,p 0x1a294a),(870,p 0x318c)] ?_
  decide +kernel

theorem step267754 : Forces 13 101 13 [1,5,0,8,0,0,9,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step267755 : Forces 13 101 13 [1,5,12,8,0,0,9,2,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step408047 : Forces 13 101 15 [1,5,0,8,12,0,9,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408048 : Forces 13 101 15 [1,5,14,8,12,0,9,2,0,10,3,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step408049 : Forces 13 101 15 [1,5,0,8,12,14,9,2,0,10,3,4] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step408050 : Forces 13 101 15 [1,5,0,8,12,0,9,2,14,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step357324 : Forces 13 101 14 [1,5,0,8,12,0,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408048⟩, True.intro⟩, True.intro⟩, step408049⟩, True.intro⟩, True.intro⟩, step408050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267756 : Forces 13 101 13 [1,5,0,8,12,0,9,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357324
  decide +kernel

theorem step408051 : Forces 13 101 15 [1,5,0,8,0,12,9,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step433819 : Forces 13 101 16 [1,5,14,8,0,12,9,2,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step433820 : Forces 13 101 16 [1,5,14,8,15,12,9,2,0,10,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step433821 : Forces 13 101 16 [1,5,14,8,0,12,9,2,15,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408052 : Forces 13 101 15 [1,5,14,8,0,12,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step433819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433822 : Forces 13 101 16 [1,5,0,8,14,12,9,2,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433823 : Forces 13 101 16 [1,5,15,8,14,12,9,2,0,10,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433824 : Forces 13 101 16 [1,5,0,8,14,12,9,2,15,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408053 : Forces 13 101 15 [1,5,0,8,14,12,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step433822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408054 : Forces 13 101 15 [1,5,0,8,0,12,9,2,14,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step357325 : Forces 13 101 14 [1,5,0,8,0,12,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408052⟩, True.intro⟩, step408053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267757 : Forces 13 101 13 [1,5,0,8,0,12,9,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357325
  decide +kernel

theorem step267758 : Forces 13 101 13 [1,5,0,8,0,0,9,2,12,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step179861 : Forces 13 101 12 [1,5,0,8,0,0,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267755⟩, True.intro⟩, step267756⟩, step267757⟩, True.intro⟩, True.intro⟩, step267758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112330 : Forces 13 101 11 [1,5,0,8,0,0,9,2,0,10,3,4] [] Required := by
  refine advance 6 8 ?_ step179861
  decide +kernel

theorem step59814 : Forces 13 101 10 [1,5,0,8,0,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112326⟩, True.intro⟩, step112327⟩, step112328⟩, True.intro⟩, True.intro⟩, step112329⟩, step112330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59815 : Forces 13 101 10 [1,5,0,8,0,0,0,2,9,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a9a231482c518828c2),(527,p 0x3262923148269a231482c518828c2),(526,p 0x1134529418c6)] ?_
  decide +kernel

theorem step112331 : Forces 13 101 11 [1,5,0,8,0,0,0,2,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112332 : Forces 13 101 11 [1,5,10,8,0,0,0,2,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step179862 : Forces 13 101 12 [1,5,0,8,10,0,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step179863 : Forces 13 101 12 [1,5,11,8,10,0,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357326 : Forces 13 101 14 [1,5,0,8,10,11,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357327 : Forces 13 101 14 [1,5,13,8,10,11,0,2,0,9,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step408055 : Forces 13 101 15 [1,5,0,8,10,11,13,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449379 : Forces 13 101 18 [1,5,14,8,10,11,13,2,0,9,3,4] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449380 : Forces 13 101 18 [1,5,14,8,10,11,13,2,17,9,3,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step445084 : Forces 13 101 17 [1,5,14,8,10,11,13,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step449379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433825 : Forces 13 101 16 [1,5,14,8,10,11,13,2,0,9,3,4] [] Required := by
  refine advance 9 12 ?_ step445084
  decide +kernel

theorem step408056 : Forces 13 101 15 [1,5,14,8,10,11,13,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step433825
  decide +kernel

theorem step408057 : Forces 13 101 15 [1,5,0,8,10,11,13,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357328 : Forces 13 101 14 [1,5,0,8,10,11,13,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357329 : Forces 13 101 14 [1,5,0,8,10,11,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267759 : Forces 13 101 13 [1,5,0,8,10,11,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357328⟩, True.intro⟩, step357329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179864 : Forces 13 101 12 [1,5,0,8,10,11,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267759
  decide +kernel

theorem step408058 : Forces 13 101 15 [1,5,0,8,10,0,11,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408059 : Forces 13 101 15 [1,5,14,8,10,0,11,2,0,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143188)] ?_
  decide +kernel

theorem step433826 : Forces 13 101 16 [1,5,0,8,10,14,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449381 : Forces 13 101 18 [1,5,15,8,10,14,11,2,0,9,3,4] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449382 : Forces 13 101 18 [1,5,15,8,10,14,11,2,17,9,3,4] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step445085 : Forces 13 101 17 [1,5,15,8,10,14,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step449381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433827 : Forces 13 101 16 [1,5,15,8,10,14,11,2,0,9,3,4] [] Required := by
  refine advance 9 12 ?_ step445085
  decide +kernel

theorem step433828 : Forces 13 101 16 [1,5,0,8,10,14,11,2,15,9,3,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step408060 : Forces 13 101 15 [1,5,0,8,10,14,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408061 : Forces 13 101 15 [1,5,0,8,10,0,11,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357330 : Forces 13 101 14 [1,5,0,8,10,0,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408059⟩, True.intro⟩, True.intro⟩, step408060⟩, True.intro⟩, True.intro⟩, step408061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267760 : Forces 13 101 13 [1,5,0,8,10,0,11,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step357330
  decide +kernel

theorem step179865 : Forces 13 101 12 [1,5,0,8,10,0,11,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267760
  decide +kernel

theorem step179866 : Forces 13 101 12 [1,5,0,8,10,0,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step112333 : Forces 13 101 11 [1,5,0,8,10,0,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179863⟩, True.intro⟩, True.intro⟩, step179864⟩, step179865⟩, True.intro⟩, step179866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179867 : Forces 13 101 12 [1,5,0,8,0,10,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179868 : Forces 13 101 12 [1,5,11,8,0,10,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357331 : Forces 13 101 14 [1,5,0,8,11,10,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357332 : Forces 13 101 14 [1,5,13,8,11,10,0,2,0,9,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step408062 : Forces 13 101 15 [1,5,0,8,11,10,13,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408063 : Forces 13 101 15 [1,5,14,8,11,10,13,2,0,9,3,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step408064 : Forces 13 101 15 [1,5,0,8,11,10,13,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357333 : Forces 13 101 14 [1,5,0,8,11,10,13,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357334 : Forces 13 101 14 [1,5,0,8,11,10,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267761 : Forces 13 101 13 [1,5,0,8,11,10,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357333⟩, True.intro⟩, step357334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179869 : Forces 13 101 12 [1,5,0,8,11,10,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267761
  decide +kernel

theorem step408065 : Forces 13 101 15 [1,5,0,8,0,10,11,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step433829 : Forces 13 101 16 [1,5,14,8,0,10,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step433830 : Forces 13 101 16 [1,5,14,8,15,10,11,2,0,9,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step433831 : Forces 13 101 16 [1,5,14,8,0,10,11,2,15,9,3,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step408066 : Forces 13 101 15 [1,5,14,8,0,10,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433832 : Forces 13 101 16 [1,5,0,8,14,10,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433833 : Forces 13 101 16 [1,5,15,8,14,10,11,2,0,9,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433834 : Forces 13 101 16 [1,5,0,8,14,10,11,2,15,9,3,4] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step408067 : Forces 13 101 15 [1,5,0,8,14,10,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408068 : Forces 13 101 15 [1,5,0,8,0,10,11,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357335 : Forces 13 101 14 [1,5,0,8,0,10,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408066⟩, True.intro⟩, step408067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267762 : Forces 13 101 13 [1,5,0,8,0,10,11,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step357335
  decide +kernel

theorem step179870 : Forces 13 101 12 [1,5,0,8,0,10,11,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267762
  decide +kernel

theorem step179871 : Forces 13 101 12 [1,5,0,8,0,10,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112334 : Forces 13 101 11 [1,5,0,8,0,10,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179868⟩, True.intro⟩, step179869⟩, True.intro⟩, step179870⟩, True.intro⟩, step179871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112335 : Forces 13 101 11 [1,5,0,8,0,0,10,2,0,9,3,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step112336 : Forces 13 101 11 [1,5,0,8,0,0,0,2,10,9,3,4] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step59816 : Forces 13 101 10 [1,5,0,8,0,0,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step112331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112332⟩, True.intro⟩, step112333⟩, step112334⟩, step112335⟩, True.intro⟩, step112336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27854 : Forces 13 101 9 [1,5,0,8,0,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59811⟩, True.intro⟩, step59812⟩, step59813⟩, step59814⟩, True.intro⟩, step59815⟩, step59816⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
