import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43089 : Forces 13 101 9 [1,0,7,6,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step152433 : Forces 13 101 11 [1,8,7,6,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step152434 : Forces 13 101 11 [1,8,7,6,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step152435 : Forces 13 101 11 [1,8,7,6,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step152436 : Forces 13 101 11 [1,8,7,6,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step233026 : Forces 13 101 12 [1,8,7,6,0,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step233027 : Forces 13 101 12 [1,8,7,6,11,0,0,4,10,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step327858 : Forces 13 101 13 [1,8,7,6,0,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327859 : Forces 13 101 13 [1,8,7,6,12,11,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839439c8),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step327860 : Forces 13 101 13 [1,8,7,6,0,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327861 : Forces 13 101 13 [1,8,7,6,0,11,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233028 : Forces 13 101 12 [1,8,7,6,0,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327859⟩, True.intro⟩, step327860⟩, True.intro⟩, True.intro⟩, step327861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233029 : Forces 13 101 12 [1,8,7,6,0,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step233030 : Forces 13 101 12 [1,8,7,6,0,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152437 : Forces 13 101 11 [1,8,7,6,0,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233027⟩, step233028⟩, step233029⟩, True.intro⟩, True.intro⟩, step233030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152438 : Forces 13 101 11 [1,8,7,6,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89578 : Forces 13 101 10 [1,8,7,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152434⟩, step152435⟩, step152436⟩, True.intro⟩, step152437⟩, step152438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43090 : Forces 13 101 9 [1,8,7,6,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89578
  decide +kernel

theorem step43091 : Forces 13 101 9 [1,0,7,6,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step89579 : Forces 13 101 10 [1,0,7,6,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233031 : Forces 13 101 12 [1,9,7,6,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233032 : Forces 13 101 12 [1,9,7,6,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233033 : Forces 13 101 12 [1,9,7,6,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step327862 : Forces 13 101 13 [1,9,7,6,0,8,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327863 : Forces 13 101 13 [1,9,7,6,12,8,0,4,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step327864 : Forces 13 101 13 [1,9,7,6,0,8,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327865 : Forces 13 101 13 [1,9,7,6,0,8,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233034 : Forces 13 101 12 [1,9,7,6,0,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327863⟩, True.intro⟩, step327864⟩, True.intro⟩, True.intro⟩, step327865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233035 : Forces 13 101 12 [1,9,7,6,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152439 : Forces 13 101 11 [1,9,7,6,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233032⟩, True.intro⟩, step233033⟩, True.intro⟩, step233034⟩, step233035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89580 : Forces 13 101 10 [1,9,7,6,0,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152439
  decide +kernel

theorem step89581 : Forces 13 101 10 [1,0,7,6,9,8,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89582 : Forces 13 101 10 [1,0,7,6,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step89583 : Forces 13 101 10 [1,0,7,6,0,8,0,4,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step152440 : Forces 13 101 11 [1,0,7,6,0,8,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152441 : Forces 13 101 11 [1,10,7,6,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step152442 : Forces 13 101 11 [1,0,7,6,10,8,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152443 : Forces 13 101 11 [1,0,7,6,0,8,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152444 : Forces 13 101 11 [1,0,7,6,0,8,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89584 : Forces 13 101 10 [1,0,7,6,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152441⟩, True.intro⟩, True.intro⟩, step152442⟩, True.intro⟩, step152443⟩, True.intro⟩, step152444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43092 : Forces 13 101 9 [1,0,7,6,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89580⟩, True.intro⟩, True.intro⟩, step89581⟩, True.intro⟩, step89582⟩, True.intro⟩, step89583⟩, step89584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89585 : Forces 13 101 10 [1,0,7,6,0,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89586 : Forces 13 101 10 [1,9,7,6,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step89587 : Forces 13 101 10 [1,0,7,6,9,0,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x1964c4a04a4e448314398818c3162882),(333,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step152445 : Forces 13 101 11 [1,0,7,6,0,9,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152446 : Forces 13 101 11 [1,10,7,6,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step152447 : Forces 13 101 11 [1,0,7,6,10,9,8,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step233036 : Forces 13 101 12 [1,0,7,6,0,9,8,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step233037 : Forces 13 101 12 [1,11,7,6,0,9,8,4,10,0,3,2] [] Required := by
  refine collision 0 2 6 8 12 ?_
  decide +kernel

theorem step233038 : Forces 13 101 12 [1,0,7,6,11,9,8,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step233039 : Forces 13 101 12 [1,0,7,6,0,9,8,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152448 : Forces 13 101 11 [1,0,7,6,0,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233037⟩, True.intro⟩, True.intro⟩, step233038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152449 : Forces 13 101 11 [1,0,7,6,0,9,8,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step89588 : Forces 13 101 10 [1,0,7,6,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152446⟩, True.intro⟩, True.intro⟩, step152447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152448⟩, step152449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89589 : Forces 13 101 10 [1,0,7,6,0,0,8,4,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step89590 : Forces 13 101 10 [1,0,7,6,0,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43093 : Forces 13 101 9 [1,0,7,6,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89586⟩, True.intro⟩, True.intro⟩, step89587⟩, step89588⟩, True.intro⟩, True.intro⟩, step89589⟩, step89590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89591 : Forces 13 101 10 [1,0,7,6,0,0,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step89592 : Forces 13 101 10 [1,9,7,6,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step89593 : Forces 13 101 10 [1,0,7,6,9,0,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step152450 : Forces 13 101 11 [1,0,7,6,0,9,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step152451 : Forces 13 101 11 [1,10,7,6,0,9,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0xc98a48c520992731118a40c51852882942),(286,p 0x3262922d482649cc3462902946),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step152452 : Forces 13 101 11 [1,0,7,6,10,9,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152453 : Forces 13 101 11 [1,0,7,6,0,9,10,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5246290294722394818a3162882),(527,p 0x326292314822314818a3122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step152454 : Forces 13 101 11 [1,0,7,6,0,9,0,4,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step89594 : Forces 13 101 10 [1,0,7,6,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152451⟩, True.intro⟩, True.intro⟩, step152452⟩, True.intro⟩, step152453⟩, True.intro⟩, True.intro⟩, step152454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89595 : Forces 13 101 10 [1,0,7,6,0,0,9,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step89596 : Forces 13 101 10 [1,0,7,6,0,0,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43094 : Forces 13 101 9 [1,0,7,6,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89592⟩, True.intro⟩, True.intro⟩, step89593⟩, step89594⟩, step89595⟩, True.intro⟩, True.intro⟩, step89596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43095 : Forces 13 101 9 [1,0,7,6,0,0,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19312 : Forces 13 101 8 [1,0,7,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43090⟩, True.intro⟩, True.intro⟩, step43091⟩, step43092⟩, step43093⟩, True.intro⟩, step43094⟩, step43095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43096 : Forces 13 101 9 [1,0,0,6,7,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step152455 : Forces 13 101 11 [1,8,0,6,7,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step152456 : Forces 13 101 11 [1,8,10,6,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x65931282689062873103186)] ?_
  decide +kernel

theorem step233040 : Forces 13 101 12 [1,8,0,6,7,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233041 : Forces 13 101 12 [1,8,11,6,7,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step327866 : Forces 13 101 13 [1,8,0,6,7,10,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327867 : Forces 13 101 13 [1,8,12,6,7,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step327868 : Forces 13 101 13 [1,8,0,6,7,10,11,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step327869 : Forces 13 101 13 [1,8,0,6,7,10,11,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233042 : Forces 13 101 12 [1,8,0,6,7,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327868⟩, step327869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327870 : Forces 13 101 13 [1,8,0,6,7,10,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327871 : Forces 13 101 13 [1,8,12,6,7,10,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0xc98a48c520992730839439c8),(426,p 0xc98a48a520990730839439c8),(213,p 0x32629244739839ca)] ?_
  decide +kernel

theorem step327872 : Forces 13 101 13 [1,8,0,6,7,10,12,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step327873 : Forces 13 101 13 [1,8,0,6,7,10,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233043 : Forces 13 101 12 [1,8,0,6,7,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327872⟩, True.intro⟩, True.intro⟩, step327873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327874 : Forces 13 101 13 [1,8,0,6,7,10,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327875 : Forces 13 101 13 [1,8,12,6,7,10,0,4,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a0990730839439c8)] ?_
  decide +kernel

theorem step327876 : Forces 13 101 13 [1,8,0,6,7,10,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327877 : Forces 13 101 13 [1,8,0,6,7,10,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233044 : Forces 13 101 12 [1,8,0,6,7,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327876⟩, True.intro⟩, step327877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152457 : Forces 13 101 11 [1,8,0,6,7,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233042⟩, True.intro⟩, step233043⟩, step233044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233045 : Forces 13 101 12 [1,8,0,6,7,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step327878 : Forces 13 101 13 [1,8,11,6,7,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327879 : Forces 13 101 13 [1,8,11,6,7,12,10,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step327880 : Forces 13 101 13 [1,8,11,6,7,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step327881 : Forces 13 101 13 [1,8,11,6,7,0,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233046 : Forces 13 101 12 [1,8,11,6,7,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327879⟩, True.intro⟩, True.intro⟩, step327880⟩, step327881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327882 : Forces 13 101 13 [1,8,0,6,7,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327883 : Forces 13 101 13 [1,8,12,6,7,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step327884 : Forces 13 101 13 [1,8,0,6,7,11,10,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step448806 : Forces 13 101 17 [1,8,0,6,7,11,10,4,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448807 : Forces 13 101 17 [1,8,16,6,7,11,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step448808 : Forces 13 101 17 [1,8,0,6,7,11,10,4,16,12,3,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step442882 : Forces 13 101 16 [1,8,0,6,7,11,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step448806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428007 : Forces 13 101 15 [1,8,0,6,7,11,10,4,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442882
  decide +kernel

theorem step393778 : Forces 13 101 14 [1,8,0,6,7,11,10,4,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step428007
  decide +kernel

theorem step327885 : Forces 13 101 13 [1,8,0,6,7,11,10,4,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step393778
  decide +kernel

theorem step233047 : Forces 13 101 12 [1,8,0,6,7,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327884⟩, step327885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327886 : Forces 13 101 13 [1,8,0,6,7,0,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327887 : Forces 13 101 13 [1,8,12,6,7,0,10,4,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step327888 : Forces 13 101 13 [1,8,0,6,7,12,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step327889 : Forces 13 101 13 [1,8,0,6,7,0,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233048 : Forces 13 101 12 [1,8,0,6,7,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327887⟩, True.intro⟩, True.intro⟩, step327888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233049 : Forces 13 101 12 [1,8,0,6,7,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152458 : Forces 13 101 11 [1,8,0,6,7,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233046⟩, True.intro⟩, True.intro⟩, step233047⟩, True.intro⟩, True.intro⟩, step233048⟩, step233049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233050 : Forces 13 101 12 [1,8,0,6,7,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233051 : Forces 13 101 12 [1,8,11,6,7,0,0,4,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x32629231482699062873103186),(278,p 0x19314918a4134473143188)] ?_
  decide +kernel

theorem step327890 : Forces 13 101 13 [1,8,0,6,7,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327891 : Forces 13 101 13 [1,8,12,6,7,11,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step327892 : Forces 13 101 13 [1,8,0,6,7,11,12,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step327893 : Forces 13 101 13 [1,8,0,6,7,11,0,4,10,12,3,2] [] Required := by
  refine priced 10001 [(263,p 0xc92730939441c834518828c2),(1053,p 0x4c839839ca2c418820c2)] ?_
  decide +kernel

theorem step233052 : Forces 13 101 12 [1,8,0,6,7,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327892⟩, True.intro⟩, True.intro⟩, step327893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327894 : Forces 13 101 13 [1,8,0,6,7,0,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327895 : Forces 13 101 13 [1,8,12,6,7,0,11,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step327896 : Forces 13 101 13 [1,8,0,6,7,12,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step327897 : Forces 13 101 13 [1,8,0,6,7,0,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233053 : Forces 13 101 12 [1,8,0,6,7,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327895⟩, True.intro⟩, True.intro⟩, step327896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233054 : Forces 13 101 12 [1,8,0,6,7,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152459 : Forces 13 101 11 [1,8,0,6,7,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233051⟩, True.intro⟩, True.intro⟩, step233052⟩, step233053⟩, True.intro⟩, True.intro⟩, step233054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152460 : Forces 13 101 11 [1,8,0,6,7,0,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step89597 : Forces 13 101 10 [1,8,0,6,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152456⟩, True.intro⟩, True.intro⟩, step152457⟩, step152458⟩, True.intro⟩, step152459⟩, step152460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43097 : Forces 13 101 9 [1,8,0,6,7,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89597
  decide +kernel

theorem step43098 : Forces 13 101 9 [1,0,8,6,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step43099 : Forces 13 101 9 [1,0,0,6,7,8,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step89598 : Forces 13 101 10 [1,0,0,6,7,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step233055 : Forces 13 101 12 [1,9,0,6,7,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428008 : Forces 13 101 15 [1,9,11,6,7,0,8,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step428009 : Forces 13 101 15 [1,9,11,6,7,14,8,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step428010 : Forces 13 101 15 [1,9,11,6,7,0,8,4,14,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step428011 : Forces 13 101 15 [1,9,11,6,7,0,8,4,0,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step393779 : Forces 13 101 14 [1,9,11,6,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428009⟩, True.intro⟩, True.intro⟩, step428010⟩, step428011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327898 : Forces 13 101 13 [1,9,11,6,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step393779
  decide +kernel

theorem step233056 : Forces 13 101 12 [1,9,11,6,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327898
  decide +kernel

theorem step233057 : Forces 13 101 12 [1,9,0,6,7,11,8,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step233058 : Forces 13 101 12 [1,9,0,6,7,0,8,4,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step233059 : Forces 13 101 12 [1,9,0,6,7,0,8,4,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0624e448314418834518828c2),(1667,p 0x631818c6)] ?_
  decide +kernel

theorem step152461 : Forces 13 101 11 [1,9,0,6,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233056⟩, True.intro⟩, True.intro⟩, step233057⟩, True.intro⟩, True.intro⟩, step233058⟩, step233059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89599 : Forces 13 101 10 [1,9,0,6,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152461
  decide +kernel

theorem step89600 : Forces 13 101 10 [1,0,9,6,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x1964c4a04a4e448314398818c3162882),(333,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step89601 : Forces 13 101 10 [1,0,0,6,7,9,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89602 : Forces 13 101 10 [1,0,0,6,7,0,8,4,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step89603 : Forces 13 101 10 [1,0,0,6,7,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43100 : Forces 13 101 9 [1,0,0,6,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89599⟩, step89600⟩, True.intro⟩, True.intro⟩, step89601⟩, True.intro⟩, True.intro⟩, step89602⟩, step89603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43101 : Forces 13 101 9 [1,0,0,6,7,0,0,4,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43102 : Forces 13 101 9 [1,0,0,6,7,0,0,4,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19313 : Forces 13 101 8 [1,0,0,6,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43097⟩, step43098⟩, True.intro⟩, True.intro⟩, step43099⟩, step43100⟩, True.intro⟩, step43101⟩, step43102⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
