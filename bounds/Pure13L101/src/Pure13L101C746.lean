import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31372 : Forces 13 101 9 [1,0,7,6,0,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step31373 : Forces 13 101 9 [1,8,7,6,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325282279a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step31374 : Forces 13 101 9 [1,0,7,6,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step66488 : Forces 13 101 10 [1,0,7,6,0,8,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194445 : Forces 13 101 12 [1,9,7,6,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194446 : Forces 13 101 12 [1,9,7,6,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step194447 : Forces 13 101 12 [1,9,7,6,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step283198 : Forces 13 101 13 [1,9,7,6,0,8,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283199 : Forces 13 101 13 [1,9,7,6,12,8,0,4,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step283200 : Forces 13 101 13 [1,9,7,6,0,8,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step283201 : Forces 13 101 13 [1,9,7,6,0,8,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194448 : Forces 13 101 12 [1,9,7,6,0,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283199⟩, True.intro⟩, step283200⟩, True.intro⟩, True.intro⟩, step283201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194449 : Forces 13 101 12 [1,9,7,6,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121824 : Forces 13 101 11 [1,9,7,6,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194446⟩, True.intro⟩, step194447⟩, True.intro⟩, step194448⟩, step194449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66489 : Forces 13 101 10 [1,9,7,6,0,8,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121824
  decide +kernel

theorem step66490 : Forces 13 101 10 [1,0,7,6,9,8,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66491 : Forces 13 101 10 [1,0,7,6,0,8,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step66492 : Forces 13 101 10 [1,0,7,6,0,8,0,4,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step121825 : Forces 13 101 11 [1,0,7,6,0,8,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step121826 : Forces 13 101 11 [1,10,7,6,0,8,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121827 : Forces 13 101 11 [1,0,7,6,10,8,0,4,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step121828 : Forces 13 101 11 [1,0,7,6,0,8,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121829 : Forces 13 101 11 [1,0,7,6,0,8,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66493 : Forces 13 101 10 [1,0,7,6,0,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121826⟩, True.intro⟩, True.intro⟩, step121827⟩, True.intro⟩, step121828⟩, True.intro⟩, step121829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31375 : Forces 13 101 9 [1,0,7,6,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66489⟩, True.intro⟩, True.intro⟩, step66490⟩, True.intro⟩, step66491⟩, True.intro⟩, step66492⟩, step66493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66494 : Forces 13 101 10 [1,0,7,6,0,0,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66495 : Forces 13 101 10 [1,9,7,6,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66496 : Forces 13 101 10 [1,0,7,6,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step121830 : Forces 13 101 11 [1,0,7,6,0,9,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121831 : Forces 13 101 11 [1,10,7,6,0,9,8,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step121832 : Forces 13 101 11 [1,0,7,6,10,9,8,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121833 : Forces 13 101 11 [1,0,7,6,0,9,8,4,10,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5246290314722414818a3162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121834 : Forces 13 101 11 [1,0,7,6,0,9,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66497 : Forces 13 101 10 [1,0,7,6,0,9,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121831⟩, True.intro⟩, True.intro⟩, step121832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121833⟩, step121834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66498 : Forces 13 101 10 [1,0,7,6,0,0,8,4,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step66499 : Forces 13 101 10 [1,0,7,6,0,0,8,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c9a2394818a3162882),(263,p 0xc98940c49c9a2394818a3122082),(263,p 0xc98940c49c8a2394818a3122082),(2369,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31376 : Forces 13 101 9 [1,0,7,6,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66495⟩, True.intro⟩, True.intro⟩, step66496⟩, step66497⟩, True.intro⟩, True.intro⟩, step66498⟩, step66499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31377 : Forces 13 101 9 [1,0,7,6,0,0,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(83,p 0x32629231482e9a2394818a3162882),(750,p 0x3262923148269a2314818a3162882),(292,p 0x3262922d482699a314814a3122082),(125,p 0x44d14a50e1882),(542,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step31378 : Forces 13 101 9 [1,0,7,6,0,0,0,4,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14228 : Forces 13 101 8 [1,0,7,6,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31373⟩, True.intro⟩, True.intro⟩, step31374⟩, step31375⟩, step31376⟩, True.intro⟩, step31377⟩, step31378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31379 : Forces 13 101 9 [1,0,0,6,7,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step121835 : Forces 13 101 11 [1,8,0,6,7,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step121836 : Forces 13 101 11 [1,8,10,6,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6592d282689062873103186),(1,p 0x32c9694134483143188)] ?_
  decide +kernel

theorem step121837 : Forces 13 101 11 [1,8,0,6,7,10,0,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834518828c2),(1,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step194450 : Forces 13 101 12 [1,8,0,6,7,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step194451 : Forces 13 101 12 [1,8,11,6,7,0,10,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step194452 : Forces 13 101 12 [1,8,0,6,7,11,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step194453 : Forces 13 101 12 [1,8,0,6,7,0,10,4,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step194454 : Forces 13 101 12 [1,8,0,6,7,0,10,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121838 : Forces 13 101 11 [1,8,0,6,7,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194451⟩, True.intro⟩, True.intro⟩, step194452⟩, True.intro⟩, True.intro⟩, step194453⟩, step194454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121839 : Forces 13 101 11 [1,8,0,6,7,0,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step194455 : Forces 13 101 12 [1,8,0,6,7,0,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step194456 : Forces 13 101 12 [1,8,11,6,7,0,0,4,0,10,2,3] [] Required := by
  refine priced 9999 [(588,p 0xc9894134463143188),(2353,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step412562 : Forces 13 101 15 [1,8,0,6,7,11,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step412563 : Forces 13 101 15 [1,8,14,6,7,11,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step412564 : Forces 13 101 15 [1,8,0,6,7,11,14,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step412565 : Forces 13 101 15 [1,8,0,6,7,11,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step365743 : Forces 13 101 14 [1,8,0,6,7,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412564⟩, True.intro⟩, step412565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283202 : Forces 13 101 13 [1,8,0,6,7,11,0,4,0,10,2,3] [] Required := by
  refine advance 3 5 ?_ step365743
  decide +kernel

theorem step194457 : Forces 13 101 12 [1,8,0,6,7,11,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283202
  decide +kernel

theorem step194458 : Forces 13 101 12 [1,8,0,6,7,0,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194459 : Forces 13 101 12 [1,8,0,6,7,0,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121840 : Forces 13 101 11 [1,8,0,6,7,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194456⟩, True.intro⟩, True.intro⟩, step194457⟩, step194458⟩, True.intro⟩, step194459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66500 : Forces 13 101 10 [1,8,0,6,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121836⟩, True.intro⟩, True.intro⟩, step121837⟩, step121838⟩, True.intro⟩, step121839⟩, step121840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31380 : Forces 13 101 9 [1,8,0,6,7,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66500
  decide +kernel

theorem step31381 : Forces 13 101 9 [1,0,8,6,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step31382 : Forces 13 101 9 [1,0,0,6,7,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(333,p 0x32c98941724e61072883906962882),(667,p 0x32c98941320e61072883906962882),(167,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step31383 : Forces 13 101 9 [1,0,0,6,7,0,8,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step31384 : Forces 13 101 9 [1,0,0,6,7,0,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step31385 : Forces 13 101 9 [1,0,0,6,7,0,0,4,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14229 : Forces 13 101 8 [1,0,0,6,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31380⟩, step31381⟩, True.intro⟩, True.intro⟩, step31382⟩, step31383⟩, True.intro⟩, step31384⟩, step31385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31386 : Forces 13 101 9 [1,0,0,6,0,7,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step121841 : Forces 13 101 11 [1,8,0,6,0,7,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194460 : Forces 13 101 12 [1,8,10,6,0,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194461 : Forces 13 101 12 [1,8,10,6,11,7,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step194462 : Forces 13 101 12 [1,8,10,6,0,7,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283203 : Forces 13 101 13 [1,8,10,6,0,7,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283204 : Forces 13 101 13 [1,8,10,6,12,7,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283205 : Forces 13 101 13 [1,8,10,6,0,7,12,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step283206 : Forces 13 101 13 [1,8,10,6,0,7,0,4,11,12,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step194463 : Forces 13 101 12 [1,8,10,6,0,7,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283204⟩, True.intro⟩, step283205⟩, True.intro⟩, True.intro⟩, step283206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194464 : Forces 13 101 12 [1,8,10,6,0,7,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121842 : Forces 13 101 11 [1,8,10,6,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194461⟩, True.intro⟩, step194462⟩, True.intro⟩, step194463⟩, step194464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194465 : Forces 13 101 12 [1,8,0,6,10,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194466 : Forces 13 101 12 [1,8,11,6,10,7,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step283207 : Forces 13 101 13 [1,8,0,6,10,7,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283208 : Forces 13 101 13 [1,8,12,6,10,7,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step283209 : Forces 13 101 13 [1,8,0,6,10,7,11,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step283210 : Forces 13 101 13 [1,8,0,6,10,7,11,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194467 : Forces 13 101 12 [1,8,0,6,10,7,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283209⟩, step283210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283211 : Forces 13 101 13 [1,8,0,6,10,7,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283212 : Forces 13 101 13 [1,8,12,6,10,7,0,4,11,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step283213 : Forces 13 101 13 [1,8,0,6,10,7,12,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283214 : Forces 13 101 13 [1,8,0,6,10,7,0,4,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194468 : Forces 13 101 12 [1,8,0,6,10,7,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283213⟩, True.intro⟩, True.intro⟩, step283214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194469 : Forces 13 101 12 [1,8,0,6,10,7,0,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121843 : Forces 13 101 11 [1,8,0,6,10,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194467⟩, True.intro⟩, step194468⟩, step194469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194470 : Forces 13 101 12 [1,8,0,6,0,7,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194471 : Forces 13 101 12 [1,8,11,6,0,7,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step194472 : Forces 13 101 12 [1,8,0,6,11,7,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step283215 : Forces 13 101 13 [1,8,0,6,0,7,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283216 : Forces 13 101 13 [1,8,12,6,0,7,10,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step283217 : Forces 13 101 13 [1,8,0,6,12,7,10,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step283218 : Forces 13 101 13 [1,8,0,6,0,7,10,4,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194473 : Forces 13 101 12 [1,8,0,6,0,7,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283216⟩, True.intro⟩, step283217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283219 : Forces 13 101 13 [1,8,0,6,0,7,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step283220 : Forces 13 101 13 [1,8,12,6,0,7,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step435994 : Forces 13 101 16 [1,8,0,6,12,7,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435995 : Forces 13 101 16 [1,8,15,6,12,7,10,4,0,11,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step435996 : Forces 13 101 16 [1,8,0,6,12,7,10,4,15,11,2,3] [] Required := by
  refine collision 3 7 7 12 35 ?_
  decide +kernel

theorem step412566 : Forces 13 101 15 [1,8,0,6,12,7,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365744 : Forces 13 101 14 [1,8,0,6,12,7,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412566
  decide +kernel

theorem step283221 : Forces 13 101 13 [1,8,0,6,12,7,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365744
  decide +kernel

theorem step283222 : Forces 13 101 13 [1,8,0,6,0,7,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194474 : Forces 13 101 12 [1,8,0,6,0,7,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283220⟩, True.intro⟩, step283221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121844 : Forces 13 101 11 [1,8,0,6,0,7,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194471⟩, True.intro⟩, step194472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194473⟩, step194474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194475 : Forces 13 101 12 [1,8,0,6,0,7,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283223 : Forces 13 101 13 [1,8,11,6,0,7,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283224 : Forces 13 101 13 [1,8,11,6,12,7,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step283225 : Forces 13 101 13 [1,8,11,6,0,7,12,4,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step283226 : Forces 13 101 13 [1,8,11,6,0,7,0,4,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194476 : Forces 13 101 12 [1,8,11,6,0,7,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283224⟩, True.intro⟩, step283225⟩, True.intro⟩, True.intro⟩, step283226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283227 : Forces 13 101 13 [1,8,0,6,11,7,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283228 : Forces 13 101 13 [1,8,12,6,11,7,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step283229 : Forces 13 101 13 [1,8,0,6,11,7,12,4,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step283230 : Forces 13 101 13 [1,8,0,6,11,7,0,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194477 : Forces 13 101 12 [1,8,0,6,11,7,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283229⟩, True.intro⟩, True.intro⟩, step283230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283231 : Forces 13 101 13 [1,8,0,6,0,7,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283232 : Forces 13 101 13 [1,8,12,6,0,7,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step283233 : Forces 13 101 13 [1,8,0,6,12,7,11,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step283234 : Forces 13 101 13 [1,8,0,6,0,7,11,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194478 : Forces 13 101 12 [1,8,0,6,0,7,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283232⟩, True.intro⟩, step283233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194479 : Forces 13 101 12 [1,8,0,6,0,7,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step121845 : Forces 13 101 11 [1,8,0,6,0,7,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194476⟩, True.intro⟩, step194477⟩, True.intro⟩, step194478⟩, True.intro⟩, True.intro⟩, step194479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194480 : Forces 13 101 12 [1,8,0,6,0,7,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365745 : Forces 13 101 14 [1,8,11,6,0,7,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365746 : Forces 13 101 14 [1,8,11,6,13,7,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step365747 : Forces 13 101 14 [1,8,11,6,0,7,13,4,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365748 : Forces 13 101 14 [1,8,11,6,0,7,0,4,13,10,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step283235 : Forces 13 101 13 [1,8,11,6,0,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365746⟩, True.intro⟩, step365747⟩, True.intro⟩, step365748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194481 : Forces 13 101 12 [1,8,11,6,0,7,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283235
  decide +kernel

theorem step365749 : Forces 13 101 14 [1,8,0,6,11,7,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step412567 : Forces 13 101 15 [1,8,13,6,11,7,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412568 : Forces 13 101 15 [1,8,13,6,11,7,14,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step412569 : Forces 13 101 15 [1,8,13,6,11,7,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step365750 : Forces 13 101 14 [1,8,13,6,11,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412568⟩, True.intro⟩, step412569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365751 : Forces 13 101 14 [1,8,0,6,11,7,13,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step365752 : Forces 13 101 14 [1,8,0,6,11,7,0,4,13,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step283236 : Forces 13 101 13 [1,8,0,6,11,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365751⟩, True.intro⟩, step365752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194482 : Forces 13 101 12 [1,8,0,6,11,7,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283236
  decide +kernel

theorem step194483 : Forces 13 101 12 [1,8,0,6,0,7,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194484 : Forces 13 101 12 [1,8,0,6,0,7,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121846 : Forces 13 101 11 [1,8,0,6,0,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194481⟩, True.intro⟩, step194482⟩, True.intro⟩, step194483⟩, True.intro⟩, step194484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66501 : Forces 13 101 10 [1,8,0,6,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121842⟩, True.intro⟩, step121843⟩, True.intro⟩, step121844⟩, True.intro⟩, step121845⟩, step121846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31387 : Forces 13 101 9 [1,8,0,6,0,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66501
  decide +kernel

theorem step66502 : Forces 13 101 10 [1,0,8,6,0,7,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194485 : Forces 13 101 12 [1,9,8,6,0,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194486 : Forces 13 101 12 [1,9,8,6,11,7,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step194487 : Forces 13 101 12 [1,9,8,6,0,7,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283237 : Forces 13 101 13 [1,9,8,6,0,7,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283238 : Forces 13 101 13 [1,9,8,6,12,7,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283239 : Forces 13 101 13 [1,9,8,6,0,7,12,4,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step283240 : Forces 13 101 13 [1,9,8,6,0,7,0,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194488 : Forces 13 101 12 [1,9,8,6,0,7,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283238⟩, True.intro⟩, step283239⟩, True.intro⟩, True.intro⟩, step283240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194489 : Forces 13 101 12 [1,9,8,6,0,7,0,4,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb92941120e61a2948)] ?_
  decide +kernel

theorem step121847 : Forces 13 101 11 [1,9,8,6,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194486⟩, True.intro⟩, step194487⟩, True.intro⟩, step194488⟩, step194489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66503 : Forces 13 101 10 [1,9,8,6,0,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121847
  decide +kernel

theorem step66504 : Forces 13 101 10 [1,0,8,6,9,7,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step121848 : Forces 13 101 11 [1,0,8,6,0,7,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121849 : Forces 13 101 11 [1,10,8,6,0,7,9,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step121850 : Forces 13 101 11 [1,0,8,6,10,7,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step121851 : Forces 13 101 11 [1,0,8,6,0,7,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step121852 : Forces 13 101 11 [1,0,8,6,0,7,9,4,0,10,2,3] [] Required := by
  refine priced 10005 [(556,p 0x64c4a0624e25262241481ca3162882),(2777,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step66505 : Forces 13 101 10 [1,0,8,6,0,7,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121849⟩, True.intro⟩, True.intro⟩, step121850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121851⟩, step121852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121853 : Forces 13 101 11 [1,0,8,6,0,7,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step283241 : Forces 13 101 13 [1,10,8,6,0,7,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283242 : Forces 13 101 13 [1,10,8,6,12,7,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283243 : Forces 13 101 13 [1,10,8,6,0,7,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283244 : Forces 13 101 13 [1,10,8,6,0,7,0,4,9,12,2,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step194490 : Forces 13 101 12 [1,10,8,6,0,7,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283242⟩, True.intro⟩, step283243⟩, True.intro⟩, True.intro⟩, step283244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121854 : Forces 13 101 11 [1,10,8,6,0,7,0,4,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step194490
  decide +kernel

theorem step121855 : Forces 13 101 11 [1,0,8,6,10,7,0,4,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step121856 : Forces 13 101 11 [1,0,8,6,0,7,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step121857 : Forces 13 101 11 [1,0,8,6,0,7,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step66506 : Forces 13 101 10 [1,0,8,6,0,7,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121854⟩, True.intro⟩, True.intro⟩, step121855⟩, True.intro⟩, step121856⟩, True.intro⟩, True.intro⟩, step121857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66507 : Forces 13 101 10 [1,0,8,6,0,7,0,4,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31388 : Forces 13 101 9 [1,0,8,6,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66503⟩, True.intro⟩, True.intro⟩, step66504⟩, True.intro⟩, step66505⟩, True.intro⟩, step66506⟩, step66507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31389 : Forces 13 101 9 [1,0,0,6,8,7,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(333,p 0x32c98941724e61072883906962882),(667,p 0x32c98941320e61072883906962882),(167,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step66508 : Forces 13 101 10 [1,0,0,6,0,7,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step194491 : Forces 13 101 12 [1,9,0,6,0,7,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step365753 : Forces 13 101 14 [1,9,11,6,0,7,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step365754 : Forces 13 101 14 [1,9,11,6,13,7,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step365755 : Forces 13 101 14 [1,9,11,6,0,7,8,4,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step365756 : Forces 13 101 14 [1,9,11,6,0,7,8,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step283245 : Forces 13 101 13 [1,9,11,6,0,7,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365755⟩, step365756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194492 : Forces 13 101 12 [1,9,11,6,0,7,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step283245
  decide +kernel

theorem step194493 : Forces 13 101 12 [1,9,0,6,11,7,8,4,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step194494 : Forces 13 101 12 [1,9,0,6,0,7,8,4,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step412570 : Forces 13 101 15 [1,9,0,6,0,7,8,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449586 : Forces 13 101 18 [1,9,14,6,0,7,8,4,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449587 : Forces 13 101 18 [1,9,14,6,17,7,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 24 ?_
  decide +kernel

theorem step449588 : Forces 13 101 18 [1,9,14,6,0,7,8,4,17,11,2,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step445776 : Forces 13 101 17 [1,9,14,6,0,7,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step449586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435997 : Forces 13 101 16 [1,9,14,6,0,7,8,4,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445776
  decide +kernel

theorem step412571 : Forces 13 101 15 [1,9,14,6,0,7,8,4,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step435997
  decide +kernel

theorem step412572 : Forces 13 101 15 [1,9,0,6,14,7,8,4,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step412573 : Forces 13 101 15 [1,9,0,6,0,7,8,4,14,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step365757 : Forces 13 101 14 [1,9,0,6,0,7,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412571⟩, True.intro⟩, step412572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283246 : Forces 13 101 13 [1,9,0,6,0,7,8,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365757
  decide +kernel

theorem step194495 : Forces 13 101 12 [1,9,0,6,0,7,8,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step283246
  decide +kernel

theorem step121858 : Forces 13 101 11 [1,9,0,6,0,7,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194492⟩, True.intro⟩, step194493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194494⟩, step194495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66509 : Forces 13 101 10 [1,9,0,6,0,7,8,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121858
  decide +kernel

theorem step66510 : Forces 13 101 10 [1,0,9,6,0,7,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66511 : Forces 13 101 10 [1,0,0,6,9,7,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66512 : Forces 13 101 10 [1,0,0,6,0,7,8,4,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66513 : Forces 13 101 10 [1,0,0,6,0,7,8,4,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step31390 : Forces 13 101 9 [1,0,0,6,0,7,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66509⟩, step66510⟩, True.intro⟩, step66511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66512⟩, step66513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66514 : Forces 13 101 10 [1,0,0,6,0,7,0,4,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step194496 : Forces 13 101 12 [1,9,0,6,0,7,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365758 : Forces 13 101 14 [1,9,11,6,0,7,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365759 : Forces 13 101 14 [1,9,11,6,13,7,0,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step365760 : Forces 13 101 14 [1,9,11,6,0,7,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365761 : Forces 13 101 14 [1,9,11,6,0,7,0,4,8,13,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step283247 : Forces 13 101 13 [1,9,11,6,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365759⟩, True.intro⟩, step365760⟩, True.intro⟩, True.intro⟩, step365761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194497 : Forces 13 101 12 [1,9,11,6,0,7,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step283247
  decide +kernel

theorem step194498 : Forces 13 101 12 [1,9,0,6,11,7,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step194499 : Forces 13 101 12 [1,9,0,6,0,7,11,4,8,0,2,3] [] Required := by
  refine priced 9997 [(238,p 0xc98a48c520628e314626494844618830c2),(714,p 0x32629231482239482c418820c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step194500 : Forces 13 101 12 [1,9,0,6,0,7,0,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step121859 : Forces 13 101 11 [1,9,0,6,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194497⟩, True.intro⟩, step194498⟩, True.intro⟩, step194499⟩, True.intro⟩, True.intro⟩, step194500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66515 : Forces 13 101 10 [1,9,0,6,0,7,0,4,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121859
  decide +kernel

theorem step66516 : Forces 13 101 10 [1,0,9,6,0,7,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66517 : Forces 13 101 10 [1,0,0,6,9,7,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step66518 : Forces 13 101 10 [1,0,0,6,0,7,9,4,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66519 : Forces 13 101 10 [1,0,0,6,0,7,0,4,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step31391 : Forces 13 101 9 [1,0,0,6,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step66514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66515⟩, step66516⟩, True.intro⟩, step66517⟩, True.intro⟩, step66518⟩, True.intro⟩, True.intro⟩, step66519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66520 : Forces 13 101 10 [1,0,0,6,0,7,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step66521 : Forces 13 101 10 [1,9,0,6,0,7,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step194501 : Forces 13 101 12 [1,0,9,6,0,7,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194502 : Forces 13 101 12 [1,11,9,6,0,7,0,4,0,8,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x192d282241cc3462902946),(2857,p 0x739c294a),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step194503 : Forces 13 101 12 [1,0,9,6,11,7,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step194504 : Forces 13 101 12 [1,0,9,6,0,7,11,4,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194505 : Forces 13 101 12 [1,0,9,6,0,7,0,4,11,8,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step121860 : Forces 13 101 11 [1,0,9,6,0,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194502⟩, True.intro⟩, True.intro⟩, step194503⟩, True.intro⟩, step194504⟩, True.intro⟩, step194505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66522 : Forces 13 101 10 [1,0,9,6,0,7,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step121860
  decide +kernel

theorem step66523 : Forces 13 101 10 [1,0,0,6,9,7,0,4,0,8,2,3] [] Required := by
  refine priced 9998 [(588,p 0xc98941524e61072883906962882),(392,p 0xc98941320e61072873906962882),(196,p 0x839c38a1082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step66524 : Forces 13 101 10 [1,0,0,6,0,7,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66525 : Forces 13 101 10 [1,0,0,6,0,7,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31392 : Forces 13 101 9 [1,0,0,6,0,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66521⟩, step66522⟩, True.intro⟩, step66523⟩, True.intro⟩, step66524⟩, True.intro⟩, step66525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14230 : Forces 13 101 8 [1,0,0,6,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31387⟩, step31388⟩, True.intro⟩, step31389⟩, True.intro⟩, step31390⟩, True.intro⟩, step31391⟩, step31392⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
