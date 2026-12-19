import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4642 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10218 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step10219 : Forces 15 137 12 [1,3,10,11,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step10220 : Forces 15 137 12 [1,3,10,0,6,11,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0xeba72d4657290714830941478c41862083102),(384,p 0xeba72d4657290712830841478c41852082902),(769,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step19462 : Forces 15 137 13 [1,3,10,0,6,0,8,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19463 : Forces 15 137 13 [1,3,10,12,6,0,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19464 : Forces 15 137 13 [1,3,10,0,6,12,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x75d396a2e5a50292712930949478c41862083102),(715,p 0xd96b5894a42108),(2142,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step38785 : Forces 15 137 16 [1,3,10,0,6,0,8,11,12,9,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38786 : Forces 15 137 16 [1,3,10,15,6,0,8,11,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38787 : Forces 15 137 16 [1,3,10,0,6,15,8,11,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38788 : Forces 15 137 16 [1,3,10,0,6,0,8,11,12,9,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step40626 : Forces 15 137 17 [1,3,10,0,6,0,8,11,12,9,0,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c831478c41852082902),(2,p 0x74b5a85ad244731468841842082102),(2,p 0x5ad63c63142108)] ?_
  decide +kernel

theorem step40627 : Forces 15 137 17 [1,3,10,16,6,0,8,11,12,9,0,15,5,2] [] Required := by
  refine collision 3 5 11 14 22 ?_
  decide +kernel

theorem step40628 : Forces 15 137 17 [1,3,10,0,6,16,8,11,12,9,0,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step40629 : Forces 15 137 17 [1,3,10,0,6,0,8,11,12,9,16,15,5,2] [] Required := by
  refine collision 6 9 10 12 31 ?_
  decide +kernel

theorem step38789 : Forces 15 137 16 [1,3,10,0,6,0,8,11,12,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step40626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40627⟩, True.intro⟩, step40628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35966 : Forces 15 137 15 [1,3,10,0,6,0,8,11,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38786⟩, True.intro⟩, step38787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38788⟩, step38789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29789 : Forces 15 137 14 [1,3,10,0,6,0,8,11,12,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35966
  decide +kernel

theorem step19465 : Forces 15 137 13 [1,3,10,0,6,0,8,11,12,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29789
  decide +kernel

theorem step19466 : Forces 15 137 13 [1,3,10,0,6,0,8,11,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step19467 : Forces 15 137 13 [1,3,10,0,6,0,8,11,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10221 : Forces 15 137 12 [1,3,10,0,6,0,8,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19463⟩, True.intro⟩, step19464⟩, True.intro⟩, True.intro⟩, step19465⟩, True.intro⟩, step19466⟩, step19467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19468 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19469 : Forces 15 137 13 [1,3,10,12,6,0,8,0,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19470 : Forces 15 137 13 [1,3,10,0,6,12,8,0,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19471 : Forces 15 137 13 [1,3,10,0,6,0,8,12,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19472 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,9,12,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19473 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step10222 : Forces 15 137 12 [1,3,10,0,6,0,8,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19469⟩, True.intro⟩, step19470⟩, True.intro⟩, step19471⟩, True.intro⟩, True.intro⟩, step19472⟩, step19473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10223 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,9,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step10224 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,9,0,11,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8caa520e44831468a41852082902),(434,p 0xb5acaa6420e3c63142908),(435,p 0xb5acaa2420e3c63142908),(435,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step4643 : Forces 15 137 11 [1,3,10,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10219⟩, True.intro⟩, step10220⟩, True.intro⟩, step10221⟩, step10222⟩, True.intro⟩, step10223⟩, step10224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4644 : Forces 15 137 11 [1,3,0,10,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step4645 : Forces 15 137 11 [1,3,0,0,6,10,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8eae5a0e29061482913c718838c2),(1,p 0x1d74e5a8baa520e250610828f2c518828c2),(3,p 0x7592d6a2a990838b1c318818c2)] ?_
  decide +kernel

theorem step10225 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19474 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19475 : Forces 15 137 13 [1,3,11,12,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19476 : Forces 15 137 13 [1,3,11,0,6,12,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step29790 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29791 : Forces 15 137 14 [1,3,11,13,6,0,8,10,12,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step29792 : Forces 15 137 14 [1,3,11,0,6,13,8,10,12,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29793 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,9,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step29794 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,9,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step19477 : Forces 15 137 13 [1,3,11,0,6,0,8,10,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29791⟩, True.intro⟩, step29792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29793⟩, step29794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19478 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19479 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step10226 : Forces 15 137 12 [1,3,11,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19475⟩, True.intro⟩, step19476⟩, True.intro⟩, True.intro⟩, step19477⟩, True.intro⟩, step19478⟩, step19479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10227 : Forces 15 137 12 [1,3,0,11,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0524e4c8314398834518828c2),(434,p 0xe96b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step10228 : Forces 15 137 12 [1,3,0,0,6,11,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930f2c518828c2),(834,p 0x1d5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step19480 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step29795 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29796 : Forces 15 137 14 [1,3,12,13,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step29797 : Forces 15 137 14 [1,3,12,0,6,13,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29798 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,9,13,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29799 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,9,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step19481 : Forces 15 137 13 [1,3,12,0,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29796⟩, True.intro⟩, step29797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29798⟩, step29799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19482 : Forces 15 137 13 [1,3,0,12,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19483 : Forces 15 137 13 [1,3,0,0,6,12,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19484 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step19485 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,9,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step10229 : Forces 15 137 12 [1,3,0,0,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19481⟩, step19482⟩, True.intro⟩, step19483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19484⟩, step19485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10230 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cc58e628b96940a49c990628f2c518828c2),(477,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10231 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4646 : Forces 15 137 11 [1,3,0,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10226⟩, step10227⟩, True.intro⟩, step10228⟩, True.intro⟩, True.intro⟩, step10229⟩, True.intro⟩, step10230⟩, step10231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10232 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19486 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19487 : Forces 15 137 13 [1,3,11,12,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19488 : Forces 15 137 13 [1,3,11,0,6,12,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a1cb4972d0714830a41478e41872083902),(1,p 0xeae5ad44c841c2108),(1,p 0x1d5cb5a84210),(1,p 0x74b5ac4210)] ?_
  decide +kernel

theorem step29800 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29801 : Forces 15 137 14 [1,3,11,13,6,0,8,12,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29802 : Forces 15 137 14 [1,3,11,0,6,13,8,12,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step29803 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,9,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step29804 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,9,0,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19489 : Forces 15 137 13 [1,3,11,0,6,0,8,12,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29801⟩, True.intro⟩, step29802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29803⟩, step29804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19490 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,9,12,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19491 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10233 : Forces 15 137 12 [1,3,11,0,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19487⟩, True.intro⟩, step19488⟩, True.intro⟩, step19489⟩, True.intro⟩, True.intro⟩, step19490⟩, step19491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10234 : Forces 15 137 12 [1,3,0,11,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d431692e520e4c8314398834518828c2),(434,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step10235 : Forces 15 137 12 [1,3,0,0,6,11,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step10236 : Forces 15 137 12 [1,3,0,0,6,0,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10237 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,9,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step19492 : Forces 15 137 13 [1,3,0,0,6,0,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19493 : Forces 15 137 13 [1,3,12,0,6,0,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19494 : Forces 15 137 13 [1,3,0,12,6,0,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19495 : Forces 15 137 13 [1,3,0,0,6,12,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19496 : Forces 15 137 13 [1,3,0,0,6,0,8,12,10,9,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19497 : Forces 15 137 13 [1,3,0,0,6,0,8,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10238 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step19492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19493⟩, step19494⟩, True.intro⟩, step19495⟩, True.intro⟩, step19496⟩, True.intro⟩, True.intro⟩, step19497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4647 : Forces 15 137 11 [1,3,0,0,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10233⟩, step10234⟩, True.intro⟩, step10235⟩, True.intro⟩, step10236⟩, True.intro⟩, True.intro⟩, step10237⟩, step10238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4648 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1d398b1cc51d5cb41ca92628f34618830c2),(413,p 0x1d398b1cc5195ca41c990628f34518828c2),(413,p 0x1d398b1cc5195ca41c990628f2c518828c2),(248,p 0x1cc61544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step10239 : Forces 15 137 12 [1,3,0,0,6,0,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10240 : Forces 15 137 12 [1,3,11,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10241 : Forces 15 137 12 [1,3,0,11,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10242 : Forces 15 137 12 [1,3,0,0,6,11,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step19498 : Forces 15 137 13 [1,3,0,0,6,0,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19499 : Forces 15 137 13 [1,3,12,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19500 : Forces 15 137 13 [1,3,0,12,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19501 : Forces 15 137 13 [1,3,0,0,6,12,8,11,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x3a72d464b4a0524e252612928f2c518828c2),(555,p 0x1d356a2e5250292712930f2c518828c2),(834,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step19502 : Forces 15 137 13 [1,3,0,0,6,0,8,11,12,9,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19503 : Forces 15 137 13 [1,3,0,0,6,0,8,11,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10243 : Forces 15 137 12 [1,3,0,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step19498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19499⟩, step19500⟩, True.intro⟩, step19501⟩, True.intro⟩, True.intro⟩, step19502⟩, True.intro⟩, step19503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19504 : Forces 15 137 13 [1,3,0,0,6,0,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19505 : Forces 15 137 13 [1,3,12,0,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19506 : Forces 15 137 13 [1,3,0,12,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x3a72d431692a520e4c831439882c518828c2),(370,p 0x3a62d42d692a520e4c731439882c518828c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step19507 : Forces 15 137 13 [1,3,0,0,6,12,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19508 : Forces 15 137 13 [1,3,0,0,6,0,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19509 : Forces 15 137 13 [1,3,0,0,6,0,8,0,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10244 : Forces 15 137 12 [1,3,0,0,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step19504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19505⟩, step19506⟩, True.intro⟩, step19507⟩, True.intro⟩, step19508⟩, True.intro⟩, True.intro⟩, step19509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10245 : Forces 15 137 12 [1,3,0,0,6,0,8,0,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c990628f34518828c2),(2,p 0x1754941c88e628d24418820c2),(2,p 0x154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step4649 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step10239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10240⟩, step10241⟩, True.intro⟩, step10242⟩, True.intro⟩, step10243⟩, step10244⟩, True.intro⟩, step10245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2253 : Forces 15 137 10 [1,3,0,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4643⟩, step4644⟩, True.intro⟩, step4645⟩, True.intro⟩, step4646⟩, step4647⟩, True.intro⟩, step4648⟩, step4649⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
