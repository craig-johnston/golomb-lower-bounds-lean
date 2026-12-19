import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42599 : Forces 13 101 9 [1,0,0,6,0,4,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step150658 : Forces 13 101 11 [1,8,0,6,0,4,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229931 : Forces 13 101 12 [1,8,10,6,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229932 : Forces 13 101 12 [1,8,10,6,11,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229933 : Forces 13 101 12 [1,8,10,6,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step229934 : Forces 13 101 12 [1,8,10,6,0,4,0,7,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step229935 : Forces 13 101 12 [1,8,10,6,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150659 : Forces 13 101 11 [1,8,10,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229932⟩, True.intro⟩, step229933⟩, True.intro⟩, step229934⟩, step229935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229936 : Forces 13 101 12 [1,8,0,6,10,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229937 : Forces 13 101 12 [1,8,11,6,10,4,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step323844 : Forces 13 101 13 [1,8,0,6,10,4,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323845 : Forces 13 101 13 [1,8,12,6,10,4,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step323846 : Forces 13 101 13 [1,8,0,6,10,4,11,7,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x64c524629034518828c2),(370,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step323847 : Forces 13 101 13 [1,8,0,6,10,4,11,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229938 : Forces 13 101 12 [1,8,0,6,10,4,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step323844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323846⟩, step323847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323848 : Forces 13 101 13 [1,8,0,6,10,4,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323849 : Forces 13 101 13 [1,8,12,6,10,4,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step323850 : Forces 13 101 13 [1,8,0,6,10,4,12,7,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step390812 : Forces 13 101 14 [1,8,0,6,10,4,0,7,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step390813 : Forces 13 101 14 [1,8,13,6,10,4,0,7,11,12,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step390814 : Forces 13 101 14 [1,8,0,6,10,4,13,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step323851 : Forces 13 101 13 [1,8,0,6,10,4,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step390812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229939 : Forces 13 101 12 [1,8,0,6,10,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step323848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323850⟩, True.intro⟩, True.intro⟩, step323851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229940 : Forces 13 101 12 [1,8,0,6,10,4,0,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step150660 : Forces 13 101 11 [1,8,0,6,10,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229938⟩, True.intro⟩, step229939⟩, step229940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229941 : Forces 13 101 12 [1,8,0,6,0,4,10,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229942 : Forces 13 101 12 [1,8,11,6,0,4,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step229943 : Forces 13 101 12 [1,8,0,6,11,4,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step323852 : Forces 13 101 13 [1,8,0,6,0,4,10,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323853 : Forces 13 101 13 [1,8,12,6,0,4,10,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step323854 : Forces 13 101 13 [1,8,0,6,12,4,10,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step323855 : Forces 13 101 13 [1,8,0,6,0,4,10,7,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229944 : Forces 13 101 12 [1,8,0,6,0,4,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step323852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323853⟩, True.intro⟩, step323854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229945 : Forces 13 101 12 [1,8,0,6,0,4,10,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150661 : Forces 13 101 11 [1,8,0,6,0,4,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229942⟩, True.intro⟩, step229943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229944⟩, step229945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229946 : Forces 13 101 12 [1,8,0,6,0,4,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229947 : Forces 13 101 12 [1,8,11,6,0,4,0,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step229948 : Forces 13 101 12 [1,8,0,6,11,4,0,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step323856 : Forces 13 101 13 [1,8,0,6,0,4,11,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323857 : Forces 13 101 13 [1,8,12,6,0,4,11,7,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step323858 : Forces 13 101 13 [1,8,0,6,12,4,11,7,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step323859 : Forces 13 101 13 [1,8,0,6,0,4,11,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229949 : Forces 13 101 12 [1,8,0,6,0,4,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step323856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323857⟩, True.intro⟩, step323858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323860 : Forces 13 101 13 [1,8,0,6,0,4,0,7,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323861 : Forces 13 101 13 [1,8,12,6,0,4,0,7,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step323862 : Forces 13 101 13 [1,8,0,6,12,4,0,7,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323863 : Forces 13 101 13 [1,8,0,6,0,4,12,7,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229950 : Forces 13 101 12 [1,8,0,6,0,4,0,7,10,11,3,2] [] Required := by
  refine splitGap ?_ step323860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323861⟩, True.intro⟩, step323862⟩, True.intro⟩, step323863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150662 : Forces 13 101 11 [1,8,0,6,0,4,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step229946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229947⟩, True.intro⟩, step229948⟩, True.intro⟩, step229949⟩, True.intro⟩, True.intro⟩, step229950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229951 : Forces 13 101 12 [1,8,0,6,0,4,0,7,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323864 : Forces 13 101 13 [1,8,11,6,0,4,0,7,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step323865 : Forces 13 101 13 [1,8,11,6,12,4,0,7,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1725282241cc)] ?_
  decide +kernel

theorem step323866 : Forces 13 101 13 [1,8,11,6,0,4,12,7,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step323867 : Forces 13 101 13 [1,8,11,6,0,4,0,7,12,10,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step229952 : Forces 13 101 12 [1,8,11,6,0,4,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step323864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323865⟩, True.intro⟩, step323866⟩, True.intro⟩, step323867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229953 : Forces 13 101 12 [1,8,0,6,11,4,0,7,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229954 : Forces 13 101 12 [1,8,0,6,0,4,11,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323868 : Forces 13 101 13 [1,8,0,6,0,4,0,7,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323869 : Forces 13 101 13 [1,8,12,6,0,4,0,7,11,10,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step323870 : Forces 13 101 13 [1,8,0,6,12,4,0,7,11,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step323871 : Forces 13 101 13 [1,8,0,6,0,4,12,7,11,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step229955 : Forces 13 101 12 [1,8,0,6,0,4,0,7,11,10,3,2] [] Required := by
  refine splitGap ?_ step323868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323869⟩, True.intro⟩, step323870⟩, True.intro⟩, step323871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150663 : Forces 13 101 11 [1,8,0,6,0,4,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step229951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229952⟩, True.intro⟩, step229953⟩, True.intro⟩, step229954⟩, True.intro⟩, step229955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88249 : Forces 13 101 10 [1,8,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step150658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150659⟩, True.intro⟩, step150660⟩, True.intro⟩, step150661⟩, True.intro⟩, step150662⟩, step150663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42600 : Forces 13 101 9 [1,8,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88249
  decide +kernel

theorem step88250 : Forces 13 101 10 [1,0,8,6,0,4,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229956 : Forces 13 101 12 [1,9,8,6,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229957 : Forces 13 101 12 [1,9,8,6,11,4,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229958 : Forces 13 101 12 [1,9,8,6,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step229959 : Forces 13 101 12 [1,9,8,6,0,4,0,7,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step229960 : Forces 13 101 12 [1,9,8,6,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step150664 : Forces 13 101 11 [1,9,8,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229957⟩, True.intro⟩, step229958⟩, True.intro⟩, step229959⟩, step229960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88251 : Forces 13 101 10 [1,9,8,6,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150664
  decide +kernel

theorem step88252 : Forces 13 101 10 [1,0,8,6,9,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step150665 : Forces 13 101 11 [1,0,8,6,0,4,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step323872 : Forces 13 101 13 [1,10,8,6,0,4,9,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step323873 : Forces 13 101 13 [1,10,8,6,12,4,9,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step323874 : Forces 13 101 13 [1,10,8,6,0,4,9,7,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323875 : Forces 13 101 13 [1,10,8,6,0,4,9,7,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step229961 : Forces 13 101 12 [1,10,8,6,0,4,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step323872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323874⟩, step323875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150666 : Forces 13 101 11 [1,10,8,6,0,4,9,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229961
  decide +kernel

theorem step150667 : Forces 13 101 11 [1,0,8,6,10,4,9,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step229962 : Forces 13 101 12 [1,0,8,6,0,4,9,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step229963 : Forces 13 101 12 [1,11,8,6,0,4,9,7,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step229964 : Forces 13 101 12 [1,0,8,6,11,4,9,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step229965 : Forces 13 101 12 [1,0,8,6,0,4,9,7,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150668 : Forces 13 101 11 [1,0,8,6,0,4,9,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step229962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229963⟩, True.intro⟩, True.intro⟩, step229964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150669 : Forces 13 101 11 [1,0,8,6,0,4,9,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88253 : Forces 13 101 10 [1,0,8,6,0,4,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step150665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150666⟩, True.intro⟩, True.intro⟩, step150667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150668⟩, step150669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150670 : Forces 13 101 11 [1,0,8,6,0,4,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step323876 : Forces 13 101 13 [1,10,8,6,0,4,0,7,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323877 : Forces 13 101 13 [1,10,8,6,12,4,0,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step323878 : Forces 13 101 13 [1,10,8,6,0,4,12,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step323879 : Forces 13 101 13 [1,10,8,6,0,4,0,7,9,12,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step229966 : Forces 13 101 12 [1,10,8,6,0,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step323876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323877⟩, True.intro⟩, step323878⟩, True.intro⟩, True.intro⟩, step323879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150671 : Forces 13 101 11 [1,10,8,6,0,4,0,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229966
  decide +kernel

theorem step150672 : Forces 13 101 11 [1,0,8,6,10,4,0,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step150673 : Forces 13 101 11 [1,0,8,6,0,4,10,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step150674 : Forces 13 101 11 [1,0,8,6,0,4,0,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88254 : Forces 13 101 10 [1,0,8,6,0,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step150670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150671⟩, True.intro⟩, True.intro⟩, step150672⟩, True.intro⟩, step150673⟩, True.intro⟩, True.intro⟩, step150674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88255 : Forces 13 101 10 [1,0,8,6,0,4,0,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42601 : Forces 13 101 9 [1,0,8,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88251⟩, True.intro⟩, True.intro⟩, step88252⟩, True.intro⟩, step88253⟩, True.intro⟩, step88254⟩, step88255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42602 : Forces 13 101 9 [1,0,0,6,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(238,p 0x32c98941324e610728839069a3082),(714,p 0x32c98941324e61072883906962882),(477,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step88256 : Forces 13 101 10 [1,0,0,6,0,4,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step229967 : Forces 13 101 12 [1,9,0,6,0,4,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step390815 : Forces 13 101 14 [1,9,11,6,0,4,8,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step390816 : Forces 13 101 14 [1,9,11,6,13,4,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step390817 : Forces 13 101 14 [1,9,11,6,0,4,8,7,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426342 : Forces 13 101 15 [1,9,11,6,0,4,8,7,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step426343 : Forces 13 101 15 [1,9,11,6,14,4,8,7,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step426344 : Forces 13 101 15 [1,9,11,6,0,4,8,7,14,13,3,2] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step390818 : Forces 13 101 14 [1,9,11,6,0,4,8,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step426342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323880 : Forces 13 101 13 [1,9,11,6,0,4,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step390815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390817⟩, step390818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229968 : Forces 13 101 12 [1,9,11,6,0,4,8,7,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323880
  decide +kernel

theorem step229969 : Forces 13 101 12 [1,9,0,6,11,4,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step390819 : Forces 13 101 14 [1,9,0,6,0,4,8,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390820 : Forces 13 101 14 [1,9,13,6,0,4,8,7,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step390821 : Forces 13 101 14 [1,9,0,6,13,4,8,7,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step390822 : Forces 13 101 14 [1,9,0,6,0,4,8,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323881 : Forces 13 101 13 [1,9,0,6,0,4,8,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step390819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390820⟩, True.intro⟩, step390821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229970 : Forces 13 101 12 [1,9,0,6,0,4,8,7,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323881
  decide +kernel

theorem step390823 : Forces 13 101 14 [1,9,0,6,0,4,8,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step390824 : Forces 13 101 14 [1,9,13,6,0,4,8,7,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step390825 : Forces 13 101 14 [1,9,0,6,13,4,8,7,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step390826 : Forces 13 101 14 [1,9,0,6,0,4,8,7,13,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step323882 : Forces 13 101 13 [1,9,0,6,0,4,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step390823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390824⟩, True.intro⟩, step390825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229971 : Forces 13 101 12 [1,9,0,6,0,4,8,7,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323882
  decide +kernel

theorem step150675 : Forces 13 101 11 [1,9,0,6,0,4,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229968⟩, True.intro⟩, step229969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229970⟩, step229971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88257 : Forces 13 101 10 [1,9,0,6,0,4,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150675
  decide +kernel

theorem step88258 : Forces 13 101 10 [1,0,9,6,0,4,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88259 : Forces 13 101 10 [1,0,0,6,9,4,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step88260 : Forces 13 101 10 [1,0,0,6,0,4,8,7,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88261 : Forces 13 101 10 [1,0,0,6,0,4,8,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42603 : Forces 13 101 9 [1,0,0,6,0,4,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88257⟩, step88258⟩, True.intro⟩, step88259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88260⟩, step88261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88262 : Forces 13 101 10 [1,0,0,6,0,4,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step229972 : Forces 13 101 12 [1,9,0,6,0,4,0,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323883 : Forces 13 101 13 [1,9,11,6,0,4,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323884 : Forces 13 101 13 [1,9,11,6,12,4,0,7,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step323885 : Forces 13 101 13 [1,9,11,6,0,4,12,7,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step323886 : Forces 13 101 13 [1,9,11,6,0,4,0,7,8,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229973 : Forces 13 101 12 [1,9,11,6,0,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step323883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323884⟩, True.intro⟩, step323885⟩, True.intro⟩, True.intro⟩, step323886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229974 : Forces 13 101 12 [1,9,0,6,11,4,0,7,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step229975 : Forces 13 101 12 [1,9,0,6,0,4,11,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step229976 : Forces 13 101 12 [1,9,0,6,0,4,0,7,8,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150676 : Forces 13 101 11 [1,9,0,6,0,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step229972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229973⟩, True.intro⟩, step229974⟩, True.intro⟩, step229975⟩, True.intro⟩, True.intro⟩, step229976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88263 : Forces 13 101 10 [1,9,0,6,0,4,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150676
  decide +kernel

theorem step88264 : Forces 13 101 10 [1,0,9,6,0,4,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88265 : Forces 13 101 10 [1,0,0,6,9,4,0,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step150677 : Forces 13 101 11 [1,0,0,6,0,4,9,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step323887 : Forces 13 101 13 [1,10,0,6,0,4,9,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323888 : Forces 13 101 13 [1,10,12,6,0,4,9,7,8,0,3,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step323889 : Forces 13 101 13 [1,10,0,6,12,4,9,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step323890 : Forces 13 101 13 [1,10,0,6,0,4,9,7,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step229977 : Forces 13 101 12 [1,10,0,6,0,4,9,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step323887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323888⟩, True.intro⟩, step323889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150678 : Forces 13 101 11 [1,10,0,6,0,4,9,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229977
  decide +kernel

theorem step150679 : Forces 13 101 11 [1,0,10,6,0,4,9,7,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step150680 : Forces 13 101 11 [1,0,0,6,10,4,9,7,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step150681 : Forces 13 101 11 [1,0,0,6,0,4,9,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88266 : Forces 13 101 10 [1,0,0,6,0,4,9,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step150677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150678⟩, step150679⟩, True.intro⟩, step150680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88267 : Forces 13 101 10 [1,0,0,6,0,4,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42604 : Forces 13 101 9 [1,0,0,6,0,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step88262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88263⟩, step88264⟩, True.intro⟩, step88265⟩, True.intro⟩, step88266⟩, True.intro⟩, True.intro⟩, step88267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88268 : Forces 13 101 10 [1,0,0,6,0,4,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step323891 : Forces 13 101 13 [1,9,0,6,0,4,0,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426345 : Forces 13 101 15 [1,9,12,6,0,4,0,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426346 : Forces 13 101 15 [1,9,12,6,14,4,0,7,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step426347 : Forces 13 101 15 [1,9,12,6,0,4,14,7,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step426348 : Forces 13 101 15 [1,9,12,6,0,4,0,7,14,8,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step390827 : Forces 13 101 14 [1,9,12,6,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step426345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426346⟩, True.intro⟩, step426347⟩, True.intro⟩, step426348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323892 : Forces 13 101 13 [1,9,12,6,0,4,0,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390827
  decide +kernel

theorem step426349 : Forces 13 101 15 [1,9,0,6,12,4,0,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442284 : Forces 13 101 16 [1,9,14,6,12,4,0,7,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442285 : Forces 13 101 16 [1,9,14,6,12,4,15,7,0,8,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step442286 : Forces 13 101 16 [1,9,14,6,12,4,0,7,15,8,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step426350 : Forces 13 101 15 [1,9,14,6,12,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step442284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442285⟩, True.intro⟩, step442286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426351 : Forces 13 101 15 [1,9,0,6,12,4,14,7,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step426352 : Forces 13 101 15 [1,9,0,6,12,4,0,7,14,8,3,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step390828 : Forces 13 101 14 [1,9,0,6,12,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step426349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426351⟩, True.intro⟩, step426352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323893 : Forces 13 101 13 [1,9,0,6,12,4,0,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390828
  decide +kernel

theorem step426353 : Forces 13 101 15 [1,9,0,6,0,4,12,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step426354 : Forces 13 101 15 [1,9,14,6,0,4,12,7,0,8,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442287 : Forces 13 101 16 [1,9,0,6,14,4,12,7,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442288 : Forces 13 101 16 [1,9,15,6,14,4,12,7,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step442289 : Forces 13 101 16 [1,9,0,6,14,4,12,7,15,8,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step426355 : Forces 13 101 15 [1,9,0,6,14,4,12,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step442287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442290 : Forces 13 101 16 [1,9,0,6,0,4,12,7,14,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442291 : Forces 13 101 16 [1,9,15,6,0,4,12,7,14,8,3,2] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step442292 : Forces 13 101 16 [1,9,0,6,15,4,12,7,14,8,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step426356 : Forces 13 101 15 [1,9,0,6,0,4,12,7,14,8,3,2] [] Required := by
  refine splitGap ?_ step442290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442291⟩, True.intro⟩, step442292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390829 : Forces 13 101 14 [1,9,0,6,0,4,12,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step426353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426354⟩, True.intro⟩, step426355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323894 : Forces 13 101 13 [1,9,0,6,0,4,12,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390829
  decide +kernel

theorem step323895 : Forces 13 101 13 [1,9,0,6,0,4,0,7,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step229978 : Forces 13 101 12 [1,9,0,6,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step323891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323892⟩, True.intro⟩, step323893⟩, True.intro⟩, step323894⟩, True.intro⟩, step323895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150682 : Forces 13 101 11 [1,9,0,6,0,4,0,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step229978
  decide +kernel

theorem step88269 : Forces 13 101 10 [1,9,0,6,0,4,0,7,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step150682
  decide +kernel

theorem step150683 : Forces 13 101 11 [1,0,9,6,0,4,0,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150684 : Forces 13 101 11 [1,10,9,6,0,4,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step150685 : Forces 13 101 11 [1,0,9,6,10,4,0,7,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step323896 : Forces 13 101 13 [1,0,9,6,0,4,10,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step323897 : Forces 13 101 13 [1,12,9,6,0,4,10,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step323898 : Forces 13 101 13 [1,0,9,6,12,4,10,7,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step323899 : Forces 13 101 13 [1,0,9,6,0,4,10,7,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step229979 : Forces 13 101 12 [1,0,9,6,0,4,10,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step323896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step323897⟩, True.intro⟩, True.intro⟩, step323898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150686 : Forces 13 101 11 [1,0,9,6,0,4,10,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step229979
  decide +kernel

theorem step150687 : Forces 13 101 11 [1,0,9,6,0,4,0,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88270 : Forces 13 101 10 [1,0,9,6,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step150683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150684⟩, True.intro⟩, True.intro⟩, step150685⟩, True.intro⟩, step150686⟩, True.intro⟩, step150687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88271 : Forces 13 101 10 [1,0,0,6,9,4,0,7,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88272 : Forces 13 101 10 [1,0,0,6,0,4,9,7,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88273 : Forces 13 101 10 [1,0,0,6,0,4,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42605 : Forces 13 101 9 [1,0,0,6,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step88268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88269⟩, step88270⟩, True.intro⟩, step88271⟩, True.intro⟩, step88272⟩, True.intro⟩, step88273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19201 : Forces 13 101 8 [1,0,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42600⟩, step42601⟩, True.intro⟩, step42602⟩, True.intro⟩, step42603⟩, True.intro⟩, step42604⟩, step42605⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
