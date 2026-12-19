import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42138 : Forces 13 101 9 [1,0,0,4,0,6,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step148874 : Forces 13 101 11 [1,8,0,4,0,6,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226932 : Forces 13 101 12 [1,8,10,4,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step226933 : Forces 13 101 12 [1,8,10,4,11,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step226934 : Forces 13 101 12 [1,8,10,4,0,6,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step226935 : Forces 13 101 12 [1,8,10,4,0,6,0,7,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step226936 : Forces 13 101 12 [1,8,10,4,0,6,0,7,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148875 : Forces 13 101 11 [1,8,10,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226933⟩, True.intro⟩, step226934⟩, True.intro⟩, step226935⟩, step226936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226937 : Forces 13 101 12 [1,8,0,4,10,6,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226938 : Forces 13 101 12 [1,8,11,4,10,6,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step320080 : Forces 13 101 13 [1,8,0,4,10,6,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320081 : Forces 13 101 13 [1,8,12,4,10,6,11,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step320082 : Forces 13 101 13 [1,8,0,4,10,6,11,7,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x64c524629034518828c2),(370,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320083 : Forces 13 101 13 [1,8,0,4,10,6,11,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226939 : Forces 13 101 12 [1,8,0,4,10,6,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step320080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320082⟩, step320083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320084 : Forces 13 101 13 [1,8,0,4,10,6,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320085 : Forces 13 101 13 [1,8,12,4,10,6,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step320086 : Forces 13 101 13 [1,8,0,4,10,6,12,7,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step388549 : Forces 13 101 14 [1,8,0,4,10,6,0,7,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step388550 : Forces 13 101 14 [1,8,13,4,10,6,0,7,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388551 : Forces 13 101 14 [1,8,0,4,10,6,13,7,11,12,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step320087 : Forces 13 101 13 [1,8,0,4,10,6,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step388549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226940 : Forces 13 101 12 [1,8,0,4,10,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320086⟩, True.intro⟩, True.intro⟩, step320087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226941 : Forces 13 101 12 [1,8,0,4,10,6,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148876 : Forces 13 101 11 [1,8,0,4,10,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226939⟩, True.intro⟩, step226940⟩, step226941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226942 : Forces 13 101 12 [1,8,0,4,0,6,10,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226943 : Forces 13 101 12 [1,8,11,4,0,6,10,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step226944 : Forces 13 101 12 [1,8,0,4,11,6,10,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step320088 : Forces 13 101 13 [1,8,0,4,0,6,10,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320089 : Forces 13 101 13 [1,8,12,4,0,6,10,7,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320090 : Forces 13 101 13 [1,8,0,4,12,6,10,7,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320091 : Forces 13 101 13 [1,8,0,4,0,6,10,7,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226945 : Forces 13 101 12 [1,8,0,4,0,6,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320089⟩, True.intro⟩, step320090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226946 : Forces 13 101 12 [1,8,0,4,0,6,10,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148877 : Forces 13 101 11 [1,8,0,4,0,6,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226943⟩, True.intro⟩, step226944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226945⟩, step226946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226947 : Forces 13 101 12 [1,8,0,4,0,6,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320092 : Forces 13 101 13 [1,8,11,4,0,6,0,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320093 : Forces 13 101 13 [1,8,11,4,12,6,0,7,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step320094 : Forces 13 101 13 [1,8,11,4,0,6,12,7,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step320095 : Forces 13 101 13 [1,8,11,4,0,6,0,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226948 : Forces 13 101 12 [1,8,11,4,0,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step320092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320093⟩, True.intro⟩, step320094⟩, True.intro⟩, True.intro⟩, step320095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226949 : Forces 13 101 12 [1,8,0,4,11,6,0,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226950 : Forces 13 101 12 [1,8,0,4,0,6,11,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step320096 : Forces 13 101 13 [1,8,0,4,0,6,0,7,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320097 : Forces 13 101 13 [1,8,12,4,0,6,0,7,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320098 : Forces 13 101 13 [1,8,0,4,12,6,0,7,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320099 : Forces 13 101 13 [1,8,0,4,0,6,12,7,10,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step226951 : Forces 13 101 12 [1,8,0,4,0,6,0,7,10,11,3,2] [] Required := by
  refine splitGap ?_ step320096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320097⟩, True.intro⟩, step320098⟩, True.intro⟩, step320099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148878 : Forces 13 101 11 [1,8,0,4,0,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step226947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226948⟩, True.intro⟩, step226949⟩, True.intro⟩, step226950⟩, True.intro⟩, True.intro⟩, step226951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226952 : Forces 13 101 12 [1,8,0,4,0,6,0,7,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226953 : Forces 13 101 12 [1,8,11,4,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226954 : Forces 13 101 12 [1,8,0,4,11,6,0,7,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step320100 : Forces 13 101 13 [1,8,0,4,0,6,11,7,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320101 : Forces 13 101 13 [1,8,12,4,0,6,11,7,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step320102 : Forces 13 101 13 [1,8,0,4,12,6,11,7,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step320103 : Forces 13 101 13 [1,8,0,4,0,6,11,7,12,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step226955 : Forces 13 101 12 [1,8,0,4,0,6,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step320100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320101⟩, True.intro⟩, step320102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320104 : Forces 13 101 13 [1,8,0,4,0,6,0,7,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320105 : Forces 13 101 13 [1,8,12,4,0,6,0,7,11,10,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step320106 : Forces 13 101 13 [1,8,0,4,12,6,0,7,11,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320107 : Forces 13 101 13 [1,8,0,4,0,6,12,7,11,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step226956 : Forces 13 101 12 [1,8,0,4,0,6,0,7,11,10,3,2] [] Required := by
  refine splitGap ?_ step320104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320105⟩, True.intro⟩, step320106⟩, True.intro⟩, step320107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148879 : Forces 13 101 11 [1,8,0,4,0,6,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step226952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226953⟩, True.intro⟩, step226954⟩, True.intro⟩, step226955⟩, True.intro⟩, step226956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87109 : Forces 13 101 10 [1,8,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step148874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148875⟩, True.intro⟩, step148876⟩, True.intro⟩, step148877⟩, True.intro⟩, step148878⟩, step148879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42139 : Forces 13 101 9 [1,8,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87109
  decide +kernel

theorem step87110 : Forces 13 101 10 [1,0,8,4,0,6,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step226957 : Forces 13 101 12 [1,9,8,4,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step226958 : Forces 13 101 12 [1,9,8,4,11,6,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226959 : Forces 13 101 12 [1,9,8,4,0,6,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step226960 : Forces 13 101 12 [1,9,8,4,0,6,0,7,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step226961 : Forces 13 101 12 [1,9,8,4,0,6,0,7,0,11,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xc92941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step148880 : Forces 13 101 11 [1,9,8,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226958⟩, True.intro⟩, step226959⟩, True.intro⟩, step226960⟩, step226961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87111 : Forces 13 101 10 [1,9,8,4,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148880
  decide +kernel

theorem step87112 : Forces 13 101 10 [1,0,8,4,9,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step148881 : Forces 13 101 11 [1,0,8,4,0,6,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148882 : Forces 13 101 11 [1,10,8,4,0,6,9,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step148883 : Forces 13 101 11 [1,0,8,4,10,6,9,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step226962 : Forces 13 101 12 [1,0,8,4,0,6,9,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226963 : Forces 13 101 12 [1,11,8,4,0,6,9,7,10,0,3,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step226964 : Forces 13 101 12 [1,0,8,4,11,6,9,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226965 : Forces 13 101 12 [1,0,8,4,0,6,9,7,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148884 : Forces 13 101 11 [1,0,8,4,0,6,9,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step226962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226963⟩, True.intro⟩, True.intro⟩, step226964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148885 : Forces 13 101 11 [1,0,8,4,0,6,9,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87113 : Forces 13 101 10 [1,0,8,4,0,6,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step148881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148882⟩, True.intro⟩, True.intro⟩, step148883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148884⟩, step148885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148886 : Forces 13 101 11 [1,0,8,4,0,6,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step388552 : Forces 13 101 14 [1,10,8,4,0,6,0,7,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step388553 : Forces 13 101 14 [1,10,8,4,13,6,0,7,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step388554 : Forces 13 101 14 [1,10,8,4,0,6,13,7,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step388555 : Forces 13 101 14 [1,10,8,4,0,6,0,7,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step320108 : Forces 13 101 13 [1,10,8,4,0,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step388552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388553⟩, True.intro⟩, step388554⟩, True.intro⟩, True.intro⟩, step388555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226966 : Forces 13 101 12 [1,10,8,4,0,6,0,7,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step320108
  decide +kernel

theorem step148887 : Forces 13 101 11 [1,10,8,4,0,6,0,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226966
  decide +kernel

theorem step148888 : Forces 13 101 11 [1,0,8,4,10,6,0,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148889 : Forces 13 101 11 [1,0,8,4,0,6,10,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148890 : Forces 13 101 11 [1,0,8,4,0,6,0,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step87114 : Forces 13 101 10 [1,0,8,4,0,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step148886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148887⟩, True.intro⟩, True.intro⟩, step148888⟩, True.intro⟩, step148889⟩, True.intro⟩, True.intro⟩, step148890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87115 : Forces 13 101 10 [1,0,8,4,0,6,0,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42140 : Forces 13 101 9 [1,0,8,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87111⟩, True.intro⟩, True.intro⟩, step87112⟩, True.intro⟩, step87113⟩, True.intro⟩, step87114⟩, step87115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42141 : Forces 13 101 9 [1,0,0,4,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step87116 : Forces 13 101 10 [1,0,0,4,0,6,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step226967 : Forces 13 101 12 [1,9,0,4,0,6,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226968 : Forces 13 101 12 [1,9,11,4,0,6,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226969 : Forces 13 101 12 [1,9,0,4,11,6,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320109 : Forces 13 101 13 [1,9,0,4,0,6,8,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320110 : Forces 13 101 13 [1,9,12,4,0,6,8,7,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320111 : Forces 13 101 13 [1,9,0,4,12,6,8,7,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320112 : Forces 13 101 13 [1,9,0,4,0,6,8,7,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step226970 : Forces 13 101 12 [1,9,0,4,0,6,8,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320110⟩, True.intro⟩, step320111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226971 : Forces 13 101 12 [1,9,0,4,0,6,8,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step148891 : Forces 13 101 11 [1,9,0,4,0,6,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226968⟩, True.intro⟩, step226969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226970⟩, step226971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87117 : Forces 13 101 10 [1,9,0,4,0,6,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148891
  decide +kernel

theorem step148892 : Forces 13 101 11 [1,0,9,4,0,6,8,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148893 : Forces 13 101 11 [1,10,9,4,0,6,8,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step148894 : Forces 13 101 11 [1,0,9,4,10,6,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step226972 : Forces 13 101 12 [1,0,9,4,0,6,8,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226973 : Forces 13 101 12 [1,11,9,4,0,6,8,7,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step226974 : Forces 13 101 12 [1,0,9,4,11,6,8,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226975 : Forces 13 101 12 [1,0,9,4,0,6,8,7,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step148895 : Forces 13 101 11 [1,0,9,4,0,6,8,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step226972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226973⟩, True.intro⟩, True.intro⟩, step226974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148896 : Forces 13 101 11 [1,0,9,4,0,6,8,7,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87118 : Forces 13 101 10 [1,0,9,4,0,6,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step148892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148893⟩, True.intro⟩, True.intro⟩, step148894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148895⟩, step148896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87119 : Forces 13 101 10 [1,0,0,4,9,6,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step148897 : Forces 13 101 11 [1,0,0,4,0,6,8,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320113 : Forces 13 101 13 [1,10,0,4,0,6,8,7,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320114 : Forces 13 101 13 [1,10,12,4,0,6,8,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320115 : Forces 13 101 13 [1,10,0,4,12,6,8,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320116 : Forces 13 101 13 [1,10,0,4,0,6,8,7,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step226976 : Forces 13 101 12 [1,10,0,4,0,6,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step320113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320114⟩, True.intro⟩, step320115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148898 : Forces 13 101 11 [1,10,0,4,0,6,8,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226976
  decide +kernel

theorem step148899 : Forces 13 101 11 [1,0,10,4,0,6,8,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step148900 : Forces 13 101 11 [1,0,0,4,10,6,8,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148901 : Forces 13 101 11 [1,0,0,4,0,6,8,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87120 : Forces 13 101 10 [1,0,0,4,0,6,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step148897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148898⟩, step148899⟩, True.intro⟩, step148900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87121 : Forces 13 101 10 [1,0,0,4,0,6,8,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42142 : Forces 13 101 9 [1,0,0,4,0,6,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87117⟩, step87118⟩, True.intro⟩, step87119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87120⟩, step87121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87122 : Forces 13 101 10 [1,0,0,4,0,6,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step226977 : Forces 13 101 12 [1,9,0,4,0,6,0,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226978 : Forces 13 101 12 [1,9,11,4,0,6,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step226979 : Forces 13 101 12 [1,9,0,4,11,6,0,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320117 : Forces 13 101 13 [1,9,0,4,0,6,11,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320118 : Forces 13 101 13 [1,9,12,4,0,6,11,7,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320119 : Forces 13 101 13 [1,9,0,4,12,6,11,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step320120 : Forces 13 101 13 [1,9,0,4,0,6,11,7,8,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226980 : Forces 13 101 12 [1,9,0,4,0,6,11,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step320117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320118⟩, True.intro⟩, step320119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226981 : Forces 13 101 12 [1,9,0,4,0,6,0,7,8,11,3,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step148902 : Forces 13 101 11 [1,9,0,4,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step226977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226978⟩, True.intro⟩, step226979⟩, True.intro⟩, step226980⟩, True.intro⟩, True.intro⟩, step226981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87123 : Forces 13 101 10 [1,9,0,4,0,6,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148902
  decide +kernel

theorem step148903 : Forces 13 101 11 [1,0,9,4,0,6,0,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step320121 : Forces 13 101 13 [1,10,9,4,0,6,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320122 : Forces 13 101 13 [1,10,9,4,12,6,0,7,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step320123 : Forces 13 101 13 [1,10,9,4,0,6,12,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step320124 : Forces 13 101 13 [1,10,9,4,0,6,0,7,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step226982 : Forces 13 101 12 [1,10,9,4,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step320121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320122⟩, True.intro⟩, step320123⟩, True.intro⟩, True.intro⟩, step320124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148904 : Forces 13 101 11 [1,10,9,4,0,6,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226982
  decide +kernel

theorem step148905 : Forces 13 101 11 [1,0,9,4,10,6,0,7,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226983 : Forces 13 101 12 [1,0,9,4,0,6,10,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226984 : Forces 13 101 12 [1,11,9,4,0,6,10,7,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step226985 : Forces 13 101 12 [1,0,9,4,11,6,10,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step226986 : Forces 13 101 12 [1,0,9,4,0,6,10,7,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148906 : Forces 13 101 11 [1,0,9,4,0,6,10,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step226983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226984⟩, True.intro⟩, True.intro⟩, step226985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148907 : Forces 13 101 11 [1,0,9,4,0,6,0,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87124 : Forces 13 101 10 [1,0,9,4,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step148903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148904⟩, True.intro⟩, True.intro⟩, step148905⟩, True.intro⟩, step148906⟩, True.intro⟩, True.intro⟩, step148907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87125 : Forces 13 101 10 [1,0,0,4,9,6,0,7,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step87126 : Forces 13 101 10 [1,0,0,4,0,6,9,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87127 : Forces 13 101 10 [1,0,0,4,0,6,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42143 : Forces 13 101 9 [1,0,0,4,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step87122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87123⟩, step87124⟩, True.intro⟩, step87125⟩, True.intro⟩, step87126⟩, True.intro⟩, True.intro⟩, step87127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87128 : Forces 13 101 10 [1,0,0,4,0,6,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step320125 : Forces 13 101 13 [1,9,0,4,0,6,0,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step425081 : Forces 13 101 15 [1,9,12,4,0,6,0,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step425082 : Forces 13 101 15 [1,9,12,4,14,6,0,7,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925282241cc)] ?_
  decide +kernel

theorem step425083 : Forces 13 101 15 [1,9,12,4,0,6,14,7,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step425084 : Forces 13 101 15 [1,9,12,4,0,6,0,7,14,8,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step388556 : Forces 13 101 14 [1,9,12,4,0,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step425081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425082⟩, True.intro⟩, step425083⟩, True.intro⟩, step425084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320126 : Forces 13 101 13 [1,9,12,4,0,6,0,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388556
  decide +kernel

theorem step425085 : Forces 13 101 15 [1,9,0,4,12,6,0,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step425086 : Forces 13 101 15 [1,9,14,4,12,6,0,7,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441792 : Forces 13 101 16 [1,9,0,4,12,6,14,7,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450337 : Forces 13 101 18 [1,9,15,4,12,6,14,7,0,8,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450338 : Forces 13 101 18 [1,9,15,4,12,6,14,7,17,8,3,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step448455 : Forces 13 101 17 [1,9,15,4,12,6,14,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step450337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441793 : Forces 13 101 16 [1,9,15,4,12,6,14,7,0,8,3,2] [] Required := by
  refine advance 3 5 ?_ step448455
  decide +kernel

theorem step441794 : Forces 13 101 16 [1,9,0,4,12,6,14,7,15,8,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step425087 : Forces 13 101 15 [1,9,0,4,12,6,14,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step441792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425088 : Forces 13 101 15 [1,9,0,4,12,6,0,7,14,8,3,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step388557 : Forces 13 101 14 [1,9,0,4,12,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step425085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425087⟩, True.intro⟩, step425088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320127 : Forces 13 101 13 [1,9,0,4,12,6,0,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388557
  decide +kernel

theorem step425089 : Forces 13 101 15 [1,9,0,4,0,6,12,7,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425090 : Forces 13 101 15 [1,9,14,4,0,6,12,7,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step425091 : Forces 13 101 15 [1,9,0,4,14,6,12,7,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step425092 : Forces 13 101 15 [1,9,0,4,0,6,12,7,14,8,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step388558 : Forces 13 101 14 [1,9,0,4,0,6,12,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step425089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425090⟩, True.intro⟩, step425091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320128 : Forces 13 101 13 [1,9,0,4,0,6,12,7,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388558
  decide +kernel

theorem step320129 : Forces 13 101 13 [1,9,0,4,0,6,0,7,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step226987 : Forces 13 101 12 [1,9,0,4,0,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step320125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320126⟩, True.intro⟩, step320127⟩, True.intro⟩, step320128⟩, True.intro⟩, step320129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148908 : Forces 13 101 11 [1,9,0,4,0,6,0,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226987
  decide +kernel

theorem step87129 : Forces 13 101 10 [1,9,0,4,0,6,0,7,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step148908
  decide +kernel

theorem step87130 : Forces 13 101 10 [1,0,9,4,0,6,0,7,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step87131 : Forces 13 101 10 [1,0,0,4,9,6,0,7,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step148909 : Forces 13 101 11 [1,0,0,4,0,6,9,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step148910 : Forces 13 101 11 [1,10,0,4,0,6,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step320130 : Forces 13 101 13 [1,0,10,4,0,6,9,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step320131 : Forces 13 101 13 [1,12,10,4,0,6,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step320132 : Forces 13 101 13 [1,0,10,4,12,6,9,7,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320133 : Forces 13 101 13 [1,0,10,4,0,6,9,7,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step226988 : Forces 13 101 12 [1,0,10,4,0,6,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step320130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320131⟩, True.intro⟩, True.intro⟩, step320132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148911 : Forces 13 101 11 [1,0,10,4,0,6,9,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226988
  decide +kernel

theorem step148912 : Forces 13 101 11 [1,0,0,4,10,6,9,7,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148913 : Forces 13 101 11 [1,0,0,4,0,6,9,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step87132 : Forces 13 101 10 [1,0,0,4,0,6,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step148909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148910⟩, step148911⟩, True.intro⟩, step148912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87133 : Forces 13 101 10 [1,0,0,4,0,6,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42144 : Forces 13 101 9 [1,0,0,4,0,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step87128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87129⟩, step87130⟩, True.intro⟩, step87131⟩, True.intro⟩, step87132⟩, True.intro⟩, step87133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19095 : Forces 13 101 8 [1,0,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42139⟩, step42140⟩, True.intro⟩, step42141⟩, True.intro⟩, step42142⟩, True.intro⟩, step42143⟩, step42144⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
