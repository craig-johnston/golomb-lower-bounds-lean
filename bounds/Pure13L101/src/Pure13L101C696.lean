import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30933 : Forces 13 101 9 [1,0,0,6,0,4,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step120552 : Forces 13 101 11 [1,8,0,6,0,4,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191895 : Forces 13 101 12 [1,8,10,6,0,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191896 : Forces 13 101 12 [1,8,10,6,11,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191897 : Forces 13 101 12 [1,8,10,6,0,4,11,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step191898 : Forces 13 101 12 [1,8,10,6,0,4,0,7,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step191899 : Forces 13 101 12 [1,8,10,6,0,4,0,7,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120553 : Forces 13 101 11 [1,8,10,6,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191896⟩, True.intro⟩, step191897⟩, True.intro⟩, step191898⟩, step191899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191900 : Forces 13 101 12 [1,8,0,6,10,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191901 : Forces 13 101 12 [1,8,11,6,10,4,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step191902 : Forces 13 101 12 [1,8,0,6,10,4,11,7,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step279935 : Forces 13 101 13 [1,8,0,6,10,4,0,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279936 : Forces 13 101 13 [1,8,12,6,10,4,0,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step279937 : Forces 13 101 13 [1,8,0,6,10,4,12,7,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step279938 : Forces 13 101 13 [1,8,0,6,10,4,0,7,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191903 : Forces 13 101 12 [1,8,0,6,10,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step279935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279937⟩, True.intro⟩, True.intro⟩, step279938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191904 : Forces 13 101 12 [1,8,0,6,10,4,0,7,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step120554 : Forces 13 101 11 [1,8,0,6,10,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191902⟩, True.intro⟩, step191903⟩, step191904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191905 : Forces 13 101 12 [1,8,0,6,0,4,10,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191906 : Forces 13 101 12 [1,8,11,6,0,4,10,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step191907 : Forces 13 101 12 [1,8,0,6,11,4,10,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step279939 : Forces 13 101 13 [1,8,0,6,0,4,10,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279940 : Forces 13 101 13 [1,8,12,6,0,4,10,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step279941 : Forces 13 101 13 [1,8,0,6,12,4,10,7,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step279942 : Forces 13 101 13 [1,8,0,6,0,4,10,7,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191908 : Forces 13 101 12 [1,8,0,6,0,4,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step279939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279940⟩, True.intro⟩, step279941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279943 : Forces 13 101 13 [1,8,0,6,0,4,10,7,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step279944 : Forces 13 101 13 [1,8,12,6,0,4,10,7,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step279945 : Forces 13 101 13 [1,8,0,6,12,4,10,7,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279946 : Forces 13 101 13 [1,8,0,6,0,4,10,7,12,11,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step191909 : Forces 13 101 12 [1,8,0,6,0,4,10,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step279943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279944⟩, True.intro⟩, step279945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120555 : Forces 13 101 11 [1,8,0,6,0,4,10,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191906⟩, True.intro⟩, step191907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191908⟩, step191909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191910 : Forces 13 101 12 [1,8,0,6,0,4,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191911 : Forces 13 101 12 [1,8,11,6,0,4,0,7,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step191912 : Forces 13 101 12 [1,8,0,6,11,4,0,7,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step279947 : Forces 13 101 13 [1,8,0,6,0,4,11,7,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279948 : Forces 13 101 13 [1,8,12,6,0,4,11,7,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step279949 : Forces 13 101 13 [1,8,0,6,12,4,11,7,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step279950 : Forces 13 101 13 [1,8,0,6,0,4,11,7,10,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191913 : Forces 13 101 12 [1,8,0,6,0,4,11,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step279947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279948⟩, True.intro⟩, step279949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191914 : Forces 13 101 12 [1,8,0,6,0,4,0,7,10,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120556 : Forces 13 101 11 [1,8,0,6,0,4,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step191910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191911⟩, True.intro⟩, step191912⟩, True.intro⟩, step191913⟩, True.intro⟩, True.intro⟩, step191914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191915 : Forces 13 101 12 [1,8,0,6,0,4,0,7,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191916 : Forces 13 101 12 [1,8,11,6,0,4,0,7,0,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step191917 : Forces 13 101 12 [1,8,0,6,11,4,0,7,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191918 : Forces 13 101 12 [1,8,0,6,0,4,11,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step191919 : Forces 13 101 12 [1,8,0,6,0,4,0,7,11,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120557 : Forces 13 101 11 [1,8,0,6,0,4,0,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step191915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191916⟩, True.intro⟩, step191917⟩, True.intro⟩, step191918⟩, True.intro⟩, step191919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65535 : Forces 13 101 10 [1,8,0,6,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step120552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120553⟩, True.intro⟩, step120554⟩, True.intro⟩, step120555⟩, True.intro⟩, step120556⟩, step120557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30934 : Forces 13 101 9 [1,8,0,6,0,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65535
  decide +kernel

theorem step65536 : Forces 13 101 10 [1,0,8,6,0,4,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191920 : Forces 13 101 12 [1,9,8,6,0,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191921 : Forces 13 101 12 [1,9,8,6,11,4,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191922 : Forces 13 101 12 [1,9,8,6,0,4,11,7,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step191923 : Forces 13 101 12 [1,9,8,6,0,4,0,7,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step191924 : Forces 13 101 12 [1,9,8,6,0,4,0,7,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0xc94941120e61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step120558 : Forces 13 101 11 [1,9,8,6,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191921⟩, True.intro⟩, step191922⟩, True.intro⟩, step191923⟩, step191924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65537 : Forces 13 101 10 [1,9,8,6,0,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120558
  decide +kernel

theorem step65538 : Forces 13 101 10 [1,0,8,6,9,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step120559 : Forces 13 101 11 [1,0,8,6,0,4,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120560 : Forces 13 101 11 [1,10,8,6,0,4,9,7,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step120561 : Forces 13 101 11 [1,0,8,6,10,4,9,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step120562 : Forces 13 101 11 [1,0,8,6,0,4,9,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120563 : Forces 13 101 11 [1,0,8,6,0,4,9,7,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x64c4a04a4e252622394818a3122082),(385,p 0x12948d14a40e1882),(1923,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step65539 : Forces 13 101 10 [1,0,8,6,0,4,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step120559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120560⟩, True.intro⟩, True.intro⟩, step120561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120562⟩, step120563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120564 : Forces 13 101 11 [1,0,8,6,0,4,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step279951 : Forces 13 101 13 [1,10,8,6,0,4,0,7,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279952 : Forces 13 101 13 [1,10,8,6,12,4,0,7,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step279953 : Forces 13 101 13 [1,10,8,6,0,4,12,7,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step279954 : Forces 13 101 13 [1,10,8,6,0,4,0,7,9,12,2,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step191925 : Forces 13 101 12 [1,10,8,6,0,4,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step279951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279952⟩, True.intro⟩, step279953⟩, True.intro⟩, True.intro⟩, step279954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120565 : Forces 13 101 11 [1,10,8,6,0,4,0,7,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191925
  decide +kernel

theorem step120566 : Forces 13 101 11 [1,0,8,6,10,4,0,7,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step120567 : Forces 13 101 11 [1,0,8,6,0,4,10,7,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step120568 : Forces 13 101 11 [1,0,8,6,0,4,0,7,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65540 : Forces 13 101 10 [1,0,8,6,0,4,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step120564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120565⟩, True.intro⟩, True.intro⟩, step120566⟩, True.intro⟩, step120567⟩, True.intro⟩, True.intro⟩, step120568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65541 : Forces 13 101 10 [1,0,8,6,0,4,0,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step30935 : Forces 13 101 9 [1,0,8,6,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65537⟩, True.intro⟩, True.intro⟩, step65538⟩, True.intro⟩, step65539⟩, True.intro⟩, step65540⟩, step65541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30936 : Forces 13 101 9 [1,0,0,6,8,4,0,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step65542 : Forces 13 101 10 [1,0,0,6,0,4,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step191926 : Forces 13 101 12 [1,9,0,6,0,4,8,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step363630 : Forces 13 101 14 [1,9,11,6,0,4,8,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step363631 : Forces 13 101 14 [1,9,11,6,13,4,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step363632 : Forces 13 101 14 [1,9,11,6,0,4,8,7,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363633 : Forces 13 101 14 [1,9,11,6,0,4,8,7,0,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step279955 : Forces 13 101 13 [1,9,11,6,0,4,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step363630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363632⟩, step363633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191927 : Forces 13 101 12 [1,9,11,6,0,4,8,7,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279955
  decide +kernel

theorem step191928 : Forces 13 101 12 [1,9,0,6,11,4,8,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step363634 : Forces 13 101 14 [1,9,0,6,0,4,8,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363635 : Forces 13 101 14 [1,9,13,6,0,4,8,7,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step363636 : Forces 13 101 14 [1,9,0,6,13,4,8,7,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step363637 : Forces 13 101 14 [1,9,0,6,0,4,8,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279956 : Forces 13 101 13 [1,9,0,6,0,4,8,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step363634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363635⟩, True.intro⟩, step363636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191929 : Forces 13 101 12 [1,9,0,6,0,4,8,7,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279956
  decide +kernel

theorem step411427 : Forces 13 101 15 [1,9,0,6,0,4,8,7,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449545 : Forces 13 101 18 [1,9,14,6,0,4,8,7,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449546 : Forces 13 101 18 [1,9,14,6,17,4,8,7,0,11,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step449547 : Forces 13 101 18 [1,9,14,6,0,4,8,7,17,11,2,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step445672 : Forces 13 101 17 [1,9,14,6,0,4,8,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step449545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435519 : Forces 13 101 16 [1,9,14,6,0,4,8,7,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445672
  decide +kernel

theorem step411428 : Forces 13 101 15 [1,9,14,6,0,4,8,7,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step435519
  decide +kernel

theorem step411429 : Forces 13 101 15 [1,9,0,6,14,4,8,7,0,11,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c4a4c34418820c2),(2143,p 0x94a420c6)] ?_
  decide +kernel

theorem step411430 : Forces 13 101 15 [1,9,0,6,0,4,8,7,14,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step363638 : Forces 13 101 14 [1,9,0,6,0,4,8,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step411427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411428⟩, True.intro⟩, step411429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279957 : Forces 13 101 13 [1,9,0,6,0,4,8,7,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363638
  decide +kernel

theorem step191930 : Forces 13 101 12 [1,9,0,6,0,4,8,7,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step279957
  decide +kernel

theorem step120569 : Forces 13 101 11 [1,9,0,6,0,4,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191927⟩, True.intro⟩, step191928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191929⟩, step191930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65543 : Forces 13 101 10 [1,9,0,6,0,4,8,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120569
  decide +kernel

theorem step65544 : Forces 13 101 10 [1,0,9,6,0,4,8,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65545 : Forces 13 101 10 [1,0,0,6,9,4,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step65546 : Forces 13 101 10 [1,0,0,6,0,4,8,7,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65547 : Forces 13 101 10 [1,0,0,6,0,4,8,7,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step30937 : Forces 13 101 9 [1,0,0,6,0,4,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65543⟩, step65544⟩, True.intro⟩, step65545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65546⟩, step65547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65548 : Forces 13 101 10 [1,0,0,6,0,4,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step191931 : Forces 13 101 12 [1,9,0,6,0,4,0,7,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279958 : Forces 13 101 13 [1,9,11,6,0,4,0,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279959 : Forces 13 101 13 [1,9,11,6,12,4,0,7,8,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279960 : Forces 13 101 13 [1,9,11,6,0,4,12,7,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step279961 : Forces 13 101 13 [1,9,11,6,0,4,0,7,8,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191932 : Forces 13 101 12 [1,9,11,6,0,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step279958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279959⟩, True.intro⟩, step279960⟩, True.intro⟩, True.intro⟩, step279961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191933 : Forces 13 101 12 [1,9,0,6,11,4,0,7,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step191934 : Forces 13 101 12 [1,9,0,6,0,4,11,7,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step191935 : Forces 13 101 12 [1,9,0,6,0,4,0,7,8,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step120570 : Forces 13 101 11 [1,9,0,6,0,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step191931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191932⟩, True.intro⟩, step191933⟩, True.intro⟩, step191934⟩, True.intro⟩, True.intro⟩, step191935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65549 : Forces 13 101 10 [1,9,0,6,0,4,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120570
  decide +kernel

theorem step65550 : Forces 13 101 10 [1,0,9,6,0,4,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step65551 : Forces 13 101 10 [1,0,0,6,9,4,0,7,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step65552 : Forces 13 101 10 [1,0,0,6,0,4,9,7,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65553 : Forces 13 101 10 [1,0,0,6,0,4,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30938 : Forces 13 101 9 [1,0,0,6,0,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step65548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65549⟩, step65550⟩, True.intro⟩, step65551⟩, True.intro⟩, step65552⟩, True.intro⟩, True.intro⟩, step65553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65554 : Forces 13 101 10 [1,0,0,6,0,4,0,7,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step65555 : Forces 13 101 10 [1,9,0,6,0,4,0,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step191936 : Forces 13 101 12 [1,0,9,6,0,4,0,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191937 : Forces 13 101 12 [1,11,9,6,0,4,0,7,0,8,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step191938 : Forces 13 101 12 [1,0,9,6,11,4,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step191939 : Forces 13 101 12 [1,0,9,6,0,4,11,7,0,8,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step191940 : Forces 13 101 12 [1,0,9,6,0,4,0,7,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120571 : Forces 13 101 11 [1,0,9,6,0,4,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step191936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191937⟩, True.intro⟩, True.intro⟩, step191938⟩, True.intro⟩, step191939⟩, True.intro⟩, step191940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65556 : Forces 13 101 10 [1,0,9,6,0,4,0,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step120571
  decide +kernel

theorem step65557 : Forces 13 101 10 [1,0,0,6,9,4,0,7,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65558 : Forces 13 101 10 [1,0,0,6,0,4,9,7,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step65559 : Forces 13 101 10 [1,0,0,6,0,4,0,7,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30939 : Forces 13 101 9 [1,0,0,6,0,4,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step65554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65555⟩, step65556⟩, True.intro⟩, step65557⟩, True.intro⟩, step65558⟩, True.intro⟩, step65559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14117 : Forces 13 101 8 [1,0,0,6,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30934⟩, step30935⟩, True.intro⟩, step30936⟩, True.intro⟩, step30937⟩, True.intro⟩, step30938⟩, step30939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30940 : Forces 13 101 9 [1,0,0,6,0,4,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step120572 : Forces 13 101 11 [1,8,0,6,0,4,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191941 : Forces 13 101 12 [1,8,10,6,0,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191942 : Forces 13 101 12 [1,8,10,6,11,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279962 : Forces 13 101 13 [1,8,10,6,0,4,11,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279963 : Forces 13 101 13 [1,8,10,6,12,4,11,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279964 : Forces 13 101 13 [1,8,10,6,0,4,11,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279965 : Forces 13 101 13 [1,8,10,6,0,4,11,0,7,12,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step191943 : Forces 13 101 12 [1,8,10,6,0,4,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step279962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279963⟩, True.intro⟩, True.intro⟩, step279964⟩, True.intro⟩, step279965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191944 : Forces 13 101 12 [1,8,10,6,0,4,0,11,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step191945 : Forces 13 101 12 [1,8,10,6,0,4,0,0,7,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120573 : Forces 13 101 11 [1,8,10,6,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191942⟩, True.intro⟩, step191943⟩, step191944⟩, True.intro⟩, step191945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191946 : Forces 13 101 12 [1,8,0,6,10,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191947 : Forces 13 101 12 [1,8,11,6,10,4,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step279966 : Forces 13 101 13 [1,8,0,6,10,4,11,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279967 : Forces 13 101 13 [1,8,12,6,10,4,11,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step279968 : Forces 13 101 13 [1,8,0,6,10,4,11,12,7,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step279969 : Forces 13 101 13 [1,8,0,6,10,4,11,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191948 : Forces 13 101 12 [1,8,0,6,10,4,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step279966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279968⟩, True.intro⟩, step279969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279970 : Forces 13 101 13 [1,8,0,6,10,4,0,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279971 : Forces 13 101 13 [1,8,12,6,10,4,0,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step279972 : Forces 13 101 13 [1,8,0,6,10,4,12,11,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step279973 : Forces 13 101 13 [1,8,0,6,10,4,0,11,7,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191949 : Forces 13 101 12 [1,8,0,6,10,4,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step279970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279972⟩, True.intro⟩, True.intro⟩, step279973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191950 : Forces 13 101 12 [1,8,0,6,10,4,0,0,7,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step120574 : Forces 13 101 11 [1,8,0,6,10,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191948⟩, step191949⟩, True.intro⟩, step191950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191951 : Forces 13 101 12 [1,8,0,6,0,4,10,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279974 : Forces 13 101 13 [1,8,11,6,0,4,10,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279975 : Forces 13 101 13 [1,8,11,6,12,4,10,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step279976 : Forces 13 101 13 [1,8,11,6,0,4,10,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step279977 : Forces 13 101 13 [1,8,11,6,0,4,10,0,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191952 : Forces 13 101 12 [1,8,11,6,0,4,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step279974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279975⟩, True.intro⟩, True.intro⟩, step279976⟩, True.intro⟩, step279977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279978 : Forces 13 101 13 [1,8,0,6,11,4,10,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279979 : Forces 13 101 13 [1,8,12,6,11,4,10,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step279980 : Forces 13 101 13 [1,8,0,6,11,4,10,12,7,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step279981 : Forces 13 101 13 [1,8,0,6,11,4,10,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191953 : Forces 13 101 12 [1,8,0,6,11,4,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step279978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279980⟩, True.intro⟩, step279981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279982 : Forces 13 101 13 [1,8,0,6,0,4,10,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279983 : Forces 13 101 13 [1,8,12,6,0,4,10,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step279984 : Forces 13 101 13 [1,8,0,6,12,4,10,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step279985 : Forces 13 101 13 [1,8,0,6,0,4,10,11,7,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191954 : Forces 13 101 12 [1,8,0,6,0,4,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step279982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279983⟩, True.intro⟩, step279984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279986 : Forces 13 101 13 [1,8,0,6,0,4,10,0,7,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step279987 : Forces 13 101 13 [1,8,12,6,0,4,10,0,7,11,2,3] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step279988 : Forces 13 101 13 [1,8,0,6,12,4,10,0,7,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279989 : Forces 13 101 13 [1,8,0,6,0,4,10,12,7,11,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step191955 : Forces 13 101 12 [1,8,0,6,0,4,10,0,7,11,2,3] [] Required := by
  refine splitGap ?_ step279986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279987⟩, True.intro⟩, step279988⟩, True.intro⟩, True.intro⟩, step279989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120575 : Forces 13 101 11 [1,8,0,6,0,4,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191952⟩, True.intro⟩, step191953⟩, True.intro⟩, True.intro⟩, step191954⟩, True.intro⟩, step191955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191956 : Forces 13 101 12 [1,8,0,6,0,4,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191957 : Forces 13 101 12 [1,8,11,6,0,4,0,10,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step191958 : Forces 13 101 12 [1,8,0,6,11,4,0,10,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step279990 : Forces 13 101 13 [1,8,0,6,0,4,11,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279991 : Forces 13 101 13 [1,8,12,6,0,4,11,10,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step279992 : Forces 13 101 13 [1,8,0,6,12,4,11,10,7,0,2,3] [] Required := by
  refine priced 9998 [(513,p 0x19314918a40c51c5a8c3c618830c2),(256,p 0xc98a48c5205a8e3c618830c2)] ?_
  decide +kernel

theorem step279993 : Forces 13 101 13 [1,8,0,6,0,4,11,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191959 : Forces 13 101 12 [1,8,0,6,0,4,11,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step279990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279991⟩, True.intro⟩, step279992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191960 : Forces 13 101 12 [1,8,0,6,0,4,0,10,7,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step120576 : Forces 13 101 11 [1,8,0,6,0,4,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step191956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191957⟩, True.intro⟩, step191958⟩, True.intro⟩, step191959⟩, True.intro⟩, True.intro⟩, step191960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120577 : Forces 13 101 11 [1,8,0,6,0,4,0,0,7,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step65560 : Forces 13 101 10 [1,8,0,6,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step120572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120573⟩, True.intro⟩, step120574⟩, True.intro⟩, step120575⟩, step120576⟩, True.intro⟩, step120577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30941 : Forces 13 101 9 [1,8,0,6,0,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65560
  decide +kernel

theorem step30942 : Forces 13 101 9 [1,0,8,6,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262925d324e61e314818a3122082),(1,p 0x3262924d324e61e314818a3122082),(1,p 0x3262924d320e61e314814a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step65561 : Forces 13 101 10 [1,0,0,6,8,4,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step191961 : Forces 13 101 12 [1,9,0,6,8,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191962 : Forces 13 101 12 [1,9,11,6,8,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step191963 : Forces 13 101 12 [1,9,0,6,8,4,11,0,7,0,2,3] [] Required := by
  refine priced 9999 [(862,p 0x64c524b928389418420a34418820c2),(345,p 0x3262924c941c420c2c418820c2),(172,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step191964 : Forces 13 101 12 [1,9,0,6,8,4,0,11,7,0,2,3] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step191965 : Forces 13 101 12 [1,9,0,6,8,4,0,0,7,11,2,3] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step120578 : Forces 13 101 11 [1,9,0,6,8,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191963⟩, step191964⟩, True.intro⟩, step191965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65562 : Forces 13 101 10 [1,9,0,6,8,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120578
  decide +kernel

theorem step65563 : Forces 13 101 10 [1,0,9,6,8,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step65564 : Forces 13 101 10 [1,0,0,6,8,4,9,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65565 : Forces 13 101 10 [1,0,0,6,8,4,0,9,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step65566 : Forces 13 101 10 [1,0,0,6,8,4,0,0,7,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step30943 : Forces 13 101 9 [1,0,0,6,8,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65562⟩, step65563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65564⟩, step65565⟩, True.intro⟩, step65566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30944 : Forces 13 101 9 [1,0,0,6,0,4,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step65567 : Forces 13 101 10 [1,0,0,6,0,4,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step191966 : Forces 13 101 12 [1,9,0,6,0,4,0,8,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279994 : Forces 13 101 13 [1,9,11,6,0,4,0,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279995 : Forces 13 101 13 [1,9,11,6,12,4,0,8,7,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279996 : Forces 13 101 13 [1,9,11,6,0,4,12,8,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step279997 : Forces 13 101 13 [1,9,11,6,0,4,0,8,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191967 : Forces 13 101 12 [1,9,11,6,0,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step279994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279995⟩, True.intro⟩, step279996⟩, True.intro⟩, True.intro⟩, step279997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191968 : Forces 13 101 12 [1,9,0,6,11,4,0,8,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step191969 : Forces 13 101 12 [1,9,0,6,0,4,11,8,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step191970 : Forces 13 101 12 [1,9,0,6,0,4,0,8,7,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step120579 : Forces 13 101 11 [1,9,0,6,0,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step191966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191967⟩, True.intro⟩, step191968⟩, True.intro⟩, step191969⟩, True.intro⟩, True.intro⟩, step191970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65568 : Forces 13 101 10 [1,9,0,6,0,4,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120579
  decide +kernel

theorem step65569 : Forces 13 101 10 [1,0,9,6,0,4,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step65570 : Forces 13 101 10 [1,0,0,6,9,4,0,8,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step65571 : Forces 13 101 10 [1,0,0,6,0,4,9,8,7,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65572 : Forces 13 101 10 [1,0,0,6,0,4,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30945 : Forces 13 101 9 [1,0,0,6,0,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step65567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65568⟩, step65569⟩, True.intro⟩, step65570⟩, True.intro⟩, step65571⟩, True.intro⟩, True.intro⟩, step65572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30946 : Forces 13 101 9 [1,0,0,6,0,4,0,0,7,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14118 : Forces 13 101 8 [1,0,0,6,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30941⟩, step30942⟩, True.intro⟩, step30943⟩, True.intro⟩, step30944⟩, step30945⟩, True.intro⟩, step30946⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
